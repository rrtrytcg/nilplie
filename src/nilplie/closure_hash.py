"""Independent stock-toolchain (`v4.36.0`) full-closure theorem hasher.

Implements Hard Guardrail #2 of the Formula 1 Lean 4.36.0 & 5-Kernel Optimization Brief:
- Always executes using the **stock** Lean `v4.36.0` binary (never an alternate toolchain
  override such as `slean` or `turbo-lean`).
- For each target theorem `T`, hashes:
    1. `T.type` (canonical alpha-invariant kernel `Expr` with exact de Bruijn indices,
       binder info, universe levels, projections, literals, and constant names),
    2. Every constant transitively reachable from `T.type` through BOTH types and values
       (definitions, opaques, inductives, structures, constructors, recursors, typeclass
       instances, quotients, and axioms),
    3. The sorted list of axioms reachable from `T` (both type and proof value), enforcing
       the strict 3-axiom allowlist `{"propext", "Classical.choice", "Quot.sound"}`.
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import tempfile
from collections.abc import Sequence
from pathlib import Path
from typing import Any

from nilplie.certificates import ALLOWED_LEAN_AXIOMS

# Pure stock-Lean 4.36.0 canonical full-closure dumper.
# Runs via `lean --run closure_dumper.lean <modName> <outDir> <thm1> [<thm2> ...]`.
CLOSURE_DUMPER_LEAN = r'''import Lean
open Lean

private def serLevel : Level → String
  | .zero => "0"
  | .succ l => s!"(S {serLevel l})"
  | .max l1 l2 => s!"(M {serLevel l1} {serLevel l2})"
  | .imax l1 l2 => s!"(I {serLevel l1} {serLevel l2})"
  | .param n => s!"(P {n})"
  | .mvar id => s!"(MV {id.name})"

private def serBinderInfo : BinderInfo → String
  | .default => "d"
  | .implicit => "i"
  | .strictImplicit => "si"
  | .instImplicit => "inst"

private partial def serExpr : Expr → String
  | .bvar i => s!"(B {i})"
  | .fvar id => s!"(F {id.name})"
  | .mvar id => s!"(MV {id.name})"
  | .sort u => s!"(Sort {serLevel u})"
  | .const n us =>
    let ls := String.intercalate "," (us.map serLevel)
    s!"(C {n} [{ls}])"
  | .app f a => s!"(A {serExpr f} {serExpr a})"
  | .lam _ t b bi => s!"(L {serBinderInfo bi} {serExpr t} {serExpr b})"
  | .forallE _ t b bi => s!"(Pi {serBinderInfo bi} {serExpr t} {serExpr b})"
  | .letE _ t v b nd => s!"(Let {nd} {serExpr t} {serExpr v} {serExpr b})"
  | .lit (.natVal n) => s!"(Nat {n})"
  | .lit (.strVal s) => s!"(Str {reprStr s})"
  | .mdata _ e => serExpr e
  | .proj tn idx s => s!"(Proj {tn} {idx} {serExpr s})"

private def collectExprConsts (e : Expr) (acc : Array Name) : Array Name :=
  e.foldConsts acc fun c a => a.push c

private partial def collectAxioms (env : Environment) (roots : List Name) : Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut axioms : NameSet := {}
  let mut queue : List Name := roots
  while !queue.isEmpty do
    match queue with
    | [] => break
    | n :: rest =>
      queue := rest
      if visited.contains n then
        continue
      visited := visited.insert n
      match env.find? n with
      | none => continue
      | some ci =>
        match ci with
        | .axiomInfo _ =>
          axioms := axioms.insert n
        | _ => pure ()
        let mut refs : Array Name := collectExprConsts ci.type #[]
        match ci.value? with
        | some v => refs := collectExprConsts v refs
        | none => pure ()
        for r in refs do
          if !visited.contains r then
            queue := r :: queue
  return axioms.toArray.qsort (fun a b => a.toString < b.toString)

private partial def collectStatementClosure (env : Environment) (thmType : Expr) : Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut queue : List Name := (collectExprConsts thmType #[]).toList
  while !queue.isEmpty do
    match queue with
    | [] => break
    | n :: rest =>
      queue := rest
      if visited.contains n then
        continue
      visited := visited.insert n
      match env.find? n with
      | none => continue
      | some ci =>
        let mut refs : Array Name := collectExprConsts ci.type #[]
        match ci with
        | .defnInfo d =>
          refs := collectExprConsts d.value refs
        | .opaqueInfo o =>
          refs := collectExprConsts o.value refs
        | .inductInfo ind =>
          for a in ind.all do refs := refs.push a
          for c in ind.ctors do refs := refs.push c
        | .ctorInfo ct =>
          refs := refs.push ct.induct
        | .recInfo rc =>
          for a in rc.all do refs := refs.push a
          for rule in rc.rules do
            refs := refs.push rule.ctor
            refs := collectExprConsts rule.rhs refs
        | .thmInfo _ =>
          -- Proof irrelevance: do not traverse proof bodies of helper theorems
          pure ()
        | .axiomInfo _ => pure ()
        | .quotInfo _ => pure ()
        for r in refs do
          if !visited.contains r then
            queue := r :: queue
  return visited.toArray.qsort (fun a b => a.toString < b.toString)

private def serConstantInfo (n : Name) (ci : ConstantInfo) : String :=
  let lp := String.intercalate "," (ci.levelParams.map toString)
  let ty := serExpr ci.type
  match ci with
  | .axiomInfo ai =>
    s!"AXIOM|{n}|[{lp}]|{ai.isUnsafe}|{ty}"
  | .defnInfo di =>
    s!"DEF|{n}|[{lp}]|{di.safety == .unsafe}|{ty}|{serExpr di.value}"
  | .thmInfo _ =>
    s!"THM|{n}|[{lp}]|{ty}"
  | .opaqueInfo oi =>
    s!"OPAQUE|{n}|[{lp}]|{oi.isUnsafe}|{ty}|{serExpr oi.value}"
  | .quotInfo qi =>
    s!"QUOT|{n}|[{lp}]|{qi.kind == .type}|{ty}"
  | .inductInfo ind =>
    let allS := String.intercalate "," (ind.all.map toString)
    let ctorsS := String.intercalate "," (ind.ctors.map toString)
    s!"INDUCT|{n}|[{lp}]|{ind.numParams}|{ind.numIndices}|[{allS}]|[{ctorsS}]|{ind.isRec}|{ind.isUnsafe}|{ind.isReflexive}|{ind.isNested}|{ty}"
  | .ctorInfo ct =>
    s!"CTOR|{n}|[{lp}]|{ct.induct}|{ct.cidx}|{ct.numParams}|{ct.numFields}|{ct.isUnsafe}|{ty}"
  | .recInfo rc =>
    let allS := String.intercalate "," (rc.all.map toString)
    let rulesS := String.intercalate ";" (rc.rules.map fun r => s!"{r.ctor}:{r.nfields}:{serExpr r.rhs}")
    s!"REC|{n}|[{lp}]|[{allS}]|{rc.numParams}|{rc.numIndices}|{rc.numMotives}|{rc.numMinors}|{rc.k}|{rc.isUnsafe}|[{rulesS}]|{ty}"

private def parseName (s : String) : Name :=
  s.splitOn "." |>.foldl (fun acc part => Name.str acc part) Name.anonymous

def main (args : List String) : IO UInt32 := do
  match args with
  | modStr :: outDirStr :: thmStrs =>
    if thmStrs.isEmpty then
      IO.eprintln "Usage: closure_dumper.lean <modName> <outDir> <thm1> [<thm2> ...]"
      return 1
    initSearchPath (← findSysroot)
    let modName := parseName modStr
    let env ← importModules #[{ module := modName }] {}
    let outDir := System.FilePath.mk outDirStr
    let mut results : Array Json := #[]
    let mut idx : Nat := 0
    for thmStr in thmStrs do
      let thmName := parseName thmStr
      match env.find? thmName with
      | none =>
        IO.eprintln s!"ERROR: declaration `{thmStr}` not found in module `{modStr}`"
        return 2
      | some ci =>
        let axioms := collectAxioms env [thmName]
        let closure := collectStatementClosure env ci.type
        let outFile := outDir / s!"closure_{idx}.txt"
        let mut lines : Array String := #[]
        let lp := String.intercalate "," (ci.levelParams.map toString)
        lines := lines.push s!"TARGET|{thmName}|[{lp}]|{serExpr ci.type}"
        lines := lines.push s!"AXIOMS|{String.intercalate "," (axioms.toList.map toString)}"
        for c in closure do
          match env.find? c with
          | some cci => lines := lines.push (serConstantInfo c cci)
          | none => lines := lines.push s!"MISSING|{c}"
        IO.FS.writeFile outFile (String.intercalate "\n" lines.toList ++ "\n")
        results := results.push (Json.mkObj [
          ("theorem", toJson thmStr),
          ("closure_file", toJson outFile.toString),
          ("closure_constant_count", toJson closure.size),
          ("axioms", toJson (axioms.toList.map toString))
        ])
        idx := idx + 1
    IO.println (Json.arr results).compress
    return 0
  | _ =>
    IO.eprintln "Usage: closure_dumper.lean <modName> <outDir> <thm1> [<thm2> ...]"
    return 1
'''


def resolve_stock_lean_bin(cwd: Path | None = None) -> str:
    """Resolve the stock `lean` binary from `<lean --print-prefix>/bin` (ignoring any `slean` override).

    If `cwd` does not contain a `lean-toolchain` file, falls back to `nilplie/lean_certs`
    so `elan` always resolves the pinned `v4.36.0` toolchain regardless of temp working dirs.
    """
    candidates: list[Path | None] = []
    if cwd is not None and (cwd / "lean-toolchain").is_file():
        candidates.append(cwd)
    lean_certs_dir = Path(__file__).resolve().parents[2] / "lean_certs"
    if lean_certs_dir.is_dir():
        candidates.append(lean_certs_dir)
    candidates.append(cwd)
    candidates.append(None)

    for probe_cwd in candidates:
        res = subprocess.run(
            ["lean", "--print-prefix"],
            cwd=probe_cwd,
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode == 0 and res.stdout.strip():
            tc_bin = Path(res.stdout.strip()) / "bin"
            for suffix in (".exe", ""):
                cand = tc_bin / f"lean{suffix}"
                if cand.is_file():
                    return str(cand)
    return "lean"


def hash_module_theorems_stock(
    module_name: str,
    theorems: Sequence[str],
    *,
    olean_dir: Path,
    stock_lean_bin: str | None = None,
    enforce_allowlist: bool = True,
) -> dict[str, dict[str, Any]]:
    """Compute full-closure SHA-256 hashes for `theorems` in `module_name` using stock Lean `v4.36.0`.

    Returns a dict mapping each theorem name to:
        {
            "sha256": "<hex>",
            "closure_constant_count": <int>,
            "axioms": [<str>, ...],
            "allowlist_ok": <bool>,
            "stock_lean_version": "<version line>",
        }
    """
    lean_bin = stock_lean_bin or resolve_stock_lean_bin(olean_dir)
    ver_proc = subprocess.run([lean_bin, "--version"], capture_output=True, text=True, check=False)
    lean_version = ver_proc.stdout.strip().splitlines()[0] if ver_proc.returncode == 0 and ver_proc.stdout.strip() else "unknown"

    with tempfile.TemporaryDirectory(prefix="nilplie_closure_hash_") as tmpd:
        tmp = Path(tmpd)
        dumper = tmp / "closure_dumper.lean"
        dumper.write_text(CLOSURE_DUMPER_LEAN, encoding="utf-8", newline="\n")

        env = os.environ.copy()
        existing = env.get("LEAN_PATH", "")
        env["LEAN_PATH"] = f"{olean_dir.resolve()}{os.pathsep}{existing}" if existing else str(olean_dir.resolve())

        cmd = [lean_bin, "--run", str(dumper), module_name, str(tmp), *list(theorems)]
        proc = subprocess.run(cmd, cwd=tmp, env=env, capture_output=True, text=True, check=False)
        if proc.returncode != 0:
            raise RuntimeError(
                f"Stock closure hasher failed (rc={proc.returncode}):\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
            )

        payload = json.loads(proc.stdout.strip())
        out: dict[str, dict[str, Any]] = {}
        for item in payload:
            thm = str(item["theorem"])
            cfile = Path(str(item["closure_file"]))
            raw_bytes = cfile.read_bytes()
            digest = hashlib.sha256(raw_bytes).hexdigest()
            axioms = list(item["axioms"])
            disallowed = sorted(set(axioms) - ALLOWED_LEAN_AXIOMS)
            if enforce_allowlist and disallowed:
                raise RuntimeError(
                    f"Theorem `{thm}` uses disallowed axioms {disallowed} (all: {axioms})"
                )
            out[thm] = {
                "sha256": digest,
                "closure_constant_count": int(item["closure_constant_count"]),
                "axioms": axioms,
                "allowlist_ok": len(disallowed) == 0,
                "stock_lean_version": lean_version,
            }
        return out


def verify_closure_hashes_against_baseline(
    baseline_hashes: dict[str, dict[str, Any]],
    candidate_hashes: dict[str, dict[str, Any]],
) -> tuple[bool, list[str]]:
    """Compare candidate full-closure hashes against frozen baseline manifest.

    Returns `(all_match, diffs)`.
    """
    diffs: list[str] = []
    for thm, b_info in baseline_hashes.items():
        c_info = candidate_hashes.get(thm)
        if c_info is None:
            diffs.append(f"MISSING theorem `{thm}` in candidate hashes")
            continue
        if b_info["sha256"] != c_info["sha256"]:
            diffs.append(
                f"HASH MISMATCH for `{thm}`: baseline={b_info['sha256'][:16]}... "
                f"vs candidate={c_info['sha256'][:16]}... "
                f"(consts: {b_info.get('closure_constant_count')} -> {c_info.get('closure_constant_count')})"
            )
        if not c_info.get("allowlist_ok", False):
            diffs.append(f"AXIOM ALLOWLIST VIOLATION for `{thm}`: {c_info.get('axioms')}")
    return len(diffs) == 0, diffs
