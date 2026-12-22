import NilplieCert
import Lean

/-!
# CheckAllProjectAxioms.lean — Project-Wide Transitive Axiom Audit

Adapted from the `lean-equipartitions` release audit (`arXiv:2612.30251`).
Enumerates EVERY accessible declaration in the `NilplieCert` namespace/modules
via Lean's `Environment` API, verifies strict membership in the 3-axiom
allowlist (`propext`, `Classical.choice`, `Quot.sound`), and prints a TSV report
suitable for committing as `project-axioms.tsv`.
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let root := `NilplieCert
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut checked := 0
  let mut unavailable := 0
  for (decl, idx) in env.const2ModIdx.toList do
    let modName := env.header.moduleNames[idx.toNat]!
    if root.isPrefixOf modName then
      if (env.find? decl).isNone then
        unavailable := unavailable + 1
      else
        let deps ← Lean.collectAxioms decl
        for ax in deps do
          unless allowed.contains ax do
            throwError "Forbidden axiom {ax} in {modName}: {decl}"
        let axNames := String.intercalate "," (deps.toList.map toString)
        liftIO <| IO.println s!"{modName}\t{decl}\t{axNames}"
        checked := checked + 1
  if checked == 0 then
    throwError "No project declarations audited"
  liftIO <| IO.println s!"PROJECT_AXIOMS_DONE\t{checked}\t{unavailable}"
