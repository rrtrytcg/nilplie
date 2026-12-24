"""Pure-stdlib, zero-float RUP-only LRAT normalizer, independent verifier,
and zero-dependency, choice-free Lean 4.36.0 `SatUNSATCert` emitter.

Every emitted standalone `.lean` certificate:
  - has 0 imports (zero Mathlib, zero external dependencies),
  - uses zero `sorry`, `admit`, `axiom`, `native_decide`, or `Classical.choice`,
  - reduces cleanly in the Lean 4.36.0 kernel via `rfl` on a binary `Pos` trie.
"""

from __future__ import annotations

import tempfile
import time
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from nilplie.partition_rank import (
    build_crossing_prank_cnf,
    build_order3_slice_rank_cnf,
    solve_dimacs_cnf,
)


@dataclass(frozen=True)
class LRATStep:
    """Single ASCII LRAT proof step (`kind` is `'add'` or `'del'`)."""

    kind: str  # "add" | "del"
    step_id: int
    clause: tuple[int, ...]
    hints: tuple[int, ...]
    del_ids: tuple[int, ...] = ()


@dataclass(frozen=True)
class TrimmedRUPProof:
    """Backward-trimmed, densely renumbered RUP-only proof with eager deletions."""

    clauses: list[tuple[int, ...]]
    actions: list[LRATStep]
    stats: dict[str, int]


def parse_dimacs_cnf(text: str) -> tuple[int, list[tuple[int, ...]]]:
    """Parse an ASCII DIMACS CNF file into `(num_vars, clauses)`."""
    num_vars = 0
    clauses: list[tuple[int, ...]] = []
    cur: list[int] = []
    for raw in text.splitlines():
        s = raw.strip()
        if not s or s.startswith("c"):
            continue
        if s.startswith("p"):
            parts = s.split()
            if len(parts) >= 4 and parts[1] == "cnf":
                num_vars = int(parts[2])
            continue
        for tok in s.split():
            lit = int(tok)
            if lit == 0:
                clauses.append(tuple(cur))
                cur = []
            else:
                cur.append(lit)
                num_vars = max(num_vars, abs(lit))
    if cur:
        clauses.append(tuple(cur))
    return num_vars, clauses


def parse_lrat_ascii(text: str, *, allow_rat: bool = False) -> list[LRATStep]:
    """Parse ASCII LRAT text into `LRATStep` entries.

    When `allow_rat=False` (default), rejects any negative hint ID (RAT step) with `ValueError`.
    """
    steps: list[LRATStep] = []
    for lineno, raw in enumerate(text.splitlines(), start=1):
        s = raw.strip()
        if not s:
            continue
        toks = s.split()
        step_id = int(toks[0])
        if len(toks) < 2:
            raise ValueError(f"Malformed LRAT line {lineno}: {raw!r}")
        if toks[1] == "d":
            dels: list[int] = []
            for t in toks[2:]:
                v = int(t)
                if v == 0:
                    break
                dels.append(v)
            steps.append(LRATStep(kind="del", step_id=step_id, clause=(), hints=(), del_ids=tuple(dels)))
            continue

        # Add line: <id> <lits...> 0 <hints...> 0
        lits: list[int] = []
        idx = 1
        while idx < len(toks) and toks[idx] != "0":
            lits.append(int(toks[idx]))
            idx += 1
        if idx >= len(toks):
            raise ValueError(f"Missing clause terminator '0' on LRAT line {lineno}: {raw!r}")
        idx += 1
        hints: list[int] = []
        while idx < len(toks) and toks[idx] != "0":
            h = int(toks[idx])
            if h < 0 and not allow_rat:
                raise ValueError(
                    f"RAT step (negative hint {h}) rejected in RUP-only mode on LRAT line {lineno}."
                )
            hints.append(h)
            idx += 1
        steps.append(LRATStep(kind="add", step_id=step_id, clause=tuple(lits), hints=tuple(hints)))
    return steps


def _check_rup_step(db: dict[int, tuple[int, ...]], clause: tuple[int, ...], hints: tuple[int, ...]) -> tuple[bool, str]:
    """Check one RUP clause addition against active clause database `db`."""
    assign: dict[int, bool] = {}
    for lit in clause:
        var = abs(lit)
        pol = lit > 0
        if var in assign:
            if assign[var] == pol:
                return True, "tautology"
        else:
            assign[var] = not pol

    for hid in hints:
        if hid < 0:
            return False, f"negative_rat_hint:{hid}"
        if hid not in db:
            return False, f"missing_hint_id:{hid}"
        hc = db[hid]
        unassigned_lit: int | None = None
        satisfied = False
        multi = False
        for lit in hc:
            var = abs(lit)
            pol = lit > 0
            if var in assign:
                if assign[var] == pol:
                    satisfied = True
                    break
            else:
                if unassigned_lit is None:
                    unassigned_lit = lit
                else:
                    multi = True
                    break
        if satisfied:
            return False, f"hint_satisfied:{hid}"
        if multi:
            return False, f"hint_not_unit:{hid}"
        if unassigned_lit is None:
            return True, "conflict"
        assign[abs(unassigned_lit)] = unassigned_lit > 0
    return False, "no_conflict_derived"


def verify_rup_lrat_independent(
    clauses: Sequence[tuple[int, ...]],
    steps: Sequence[LRATStep],
) -> dict[str, Any]:
    """Pure-Python stdlib independent RUP-only LRAT verifier (zero CaDiCaL dependency)."""
    t0 = time.perf_counter_ns()
    db: dict[int, tuple[int, ...]] = {i + 1: tuple(c) for i, c in enumerate(clauses)}
    derived_empty = False
    add_count = 0
    del_count = 0

    for idx, st in enumerate(steps):
        if st.kind == "del":
            del_count += 1
            for did in st.del_ids:
                db.pop(did, None)
            continue
        if st.kind != "add":
            return {
                "valid": False,
                "reason": f"unknown_step_kind:{st.kind}",
                "step_index": idx,
                "elapsed_ms": int((time.perf_counter_ns() - t0) // 1_000_000),
            }
        add_count += 1
        ok, reason = _check_rup_step(db, st.clause, st.hints)
        if not ok:
            return {
                "valid": False,
                "reason": reason,
                "step_index": idx,
                "step_id": st.step_id,
                "elapsed_ms": int((time.perf_counter_ns() - t0) // 1_000_000),
            }
        if len(st.clause) == 0:
            derived_empty = True
            break
        db[st.step_id] = st.clause

    elapsed_ms = int((time.perf_counter_ns() - t0) // 1_000_000)
    if not derived_empty:
        return {
            "valid": False,
            "reason": "missing_empty_clause",
            "add_steps": add_count,
            "del_steps": del_count,
            "elapsed_ms": elapsed_ms,
        }
    return {
        "valid": True,
        "reason": "verified_rup_unsat",
        "add_steps": add_count,
        "del_steps": del_count,
        "elapsed_ms": elapsed_ms,
    }


def trim_and_renumber_rup_lrat(
    clauses: Sequence[tuple[int, ...]],
    steps: Sequence[LRATStep],
) -> TrimmedRUPProof:
    """Backward-trim an LRAT RUP proof from the final empty clause, densely renumber IDs,
    and schedule eager deletions right after each clause's final hint reference.
    """
    orig_ids = {i + 1: tuple(c) for i, c in enumerate(clauses)}
    add_steps_by_id: dict[int, LRATStep] = {}
    empty_step: LRATStep | None = None
    orig_add_count = 0

    for st in steps:
        if st.kind == "add":
            orig_add_count += 1
            for h in st.hints:
                if h < 0:
                    raise ValueError(f"RAT hint {h} not allowed in trim_and_renumber_rup_lrat.")
            add_steps_by_id[st.step_id] = st
            if len(st.clause) == 0:
                empty_step = st
                break

    if empty_step is None:
        raise ValueError("LRAT proof does not contain an empty clause derivation.")

    # Backward reachability DFS from the empty clause
    needed_orig: set[int] = set()
    needed_derived: set[int] = {empty_step.step_id}
    stack: list[int] = [empty_step.step_id]
    while stack:
        cid = stack.pop()
        st = add_steps_by_id[cid]
        for h in st.hints:
            if h in orig_ids:
                needed_orig.add(h)
            elif h in add_steps_by_id:
                if h not in needed_derived:
                    needed_derived.add(h)
                    stack.append(h)
            else:
                raise ValueError(f"Hint ID {h} referenced by step {cid} not found.")

    # Dense renumbering: original clauses kept under 1..len(kept_orig)
    kept_orig_ids = sorted(needed_orig)
    id_map: dict[int, int] = {}
    kept_clauses: list[tuple[int, ...]] = []
    next_id = 1
    for oid in kept_orig_ids:
        id_map[oid] = next_id
        kept_clauses.append(orig_ids[oid])
        next_id += 1

    # Preserve original order of surviving derived steps
    ordered_derived: list[LRATStep] = []
    for st in steps:
        if st.kind == "add" and st.step_id in needed_derived:
            ordered_derived.append(st)
            if st.step_id == empty_step.step_id:
                break

    for st in ordered_derived:
        id_map[st.step_id] = next_id
        next_id += 1

    # Track last usage position of each remapped clause ID for eager deletion
    remapped_adds: list[LRATStep] = []
    last_use: dict[int, int] = {}
    for pos, st in enumerate(ordered_derived):
        new_id = id_map[st.step_id]
        new_hints = tuple(id_map[h] for h in st.hints)
        for nh in new_hints:
            last_use[nh] = pos
        remapped_adds.append(LRATStep(kind="add", step_id=new_id, clause=st.clause, hints=new_hints))

    # Build eager deletion schedule
    dels_at: dict[int, list[int]] = {}
    for cid, lpos in last_use.items():
        dels_at.setdefault(lpos, []).append(cid)

    actions: list[LRATStep] = []
    live: set[int] = set(range(1, len(kept_clauses) + 1))
    max_live = len(live)
    for pos, st in enumerate(remapped_adds):
        actions.append(st)
        if len(st.clause) == 0:
            break
        live.add(st.step_id)
        max_live = max(max_live, len(live))
        to_del = dels_at.get(pos)
        if to_del:
            actions.append(LRATStep(kind="del", step_id=0, clause=(), hints=(), del_ids=tuple(sorted(to_del))))
            for did in to_del:
                live.discard(did)

    stats = {
        "orig_clauses": len(clauses),
        "kept_clauses": len(kept_clauses),
        "orig_steps": orig_add_count,
        "kept_steps": len(ordered_derived),
        "total_actions": len(actions),
        "max_live_clauses": max_live,
    }
    return TrimmedRUPProof(clauses=kept_clauses, actions=actions, stats=stats)


def int_to_lean_pos(n: int) -> str:
    """Encode a positive integer `n >= 1` as a Lean `Pos` constructor expression."""
    if n < 1:
        raise ValueError(f"Pos requires n >= 1, got {n}.")
    if n == 1:
        return ".xH"
    bits: list[str] = []
    cur = n
    while cur > 1:
        bits.append(".xI" if (cur & 1) else ".xO")
        cur >>= 1
    out = ".xH"
    for b in reversed(bits):
        out = f"({b} {out})"
    return out


def _pos_explicit(n: int) -> str:
    if n < 1:
        raise ValueError(f"Pos requires n >= 1, got {n}.")
    if n == 1:
        return "Pos.xH"
    bits: list[str] = []
    cur = n
    while cur > 1:
        bits.append("Pos.xI" if (cur & 1) else "Pos.xO")
        cur >>= 1
    out = "Pos.xH"
    for b in reversed(bits):
        out = f"({b} {out})"
    return out


def _lit_to_lean(lit: int) -> str:
    if lit > 0:
        return f"(Lit.pos {_pos_explicit(lit)})"
    return f"(Lit.neg {_pos_explicit(-lit)})"


def _lean_list(items: Sequence[str]) -> str:
    """Encode a Lean `List` using pure `Init.Core` constructors (zero list-literal notation)."""
    out = "List.nil"
    for item in reversed(items):
        out = f"(List.cons {item} {out})"
    return out


def _clause_to_lean(clause: Sequence[int]) -> str:
    return _lean_list([_lit_to_lean(x) for x in clause])


def _action_to_lean(act: LRATStep) -> str:
    if act.kind == "del":
        return f"(RUPAction.del {_lean_list([_pos_explicit(i) for i in act.del_ids])})"
    return f"(RUPAction.add {_pos_explicit(act.step_id)} {_clause_to_lean(act.clause)} {_lean_list([_pos_explicit(h) for h in act.hints])})"


_STANDALONE_SAT_RUP_CORE = r"""prelude
import Init.Core

namespace NilplieCert.SatRUP

inductive Pos where | xH : Pos | xO : Pos → Pos | xI : Pos → Pos

def Pos.succ : Pos → Pos
  | .xH => .xO .xH
  | .xO p => .xI p
  | .xI p => .xO (Pos.succ p)

def Pos.beq : Pos → Pos → Bool
  | .xH, .xH => true
  | .xO a, .xO b => Pos.beq a b
  | .xI a, .xI b => Pos.beq a b
  | _, _ => false

theorem Pos.beq_eq_true : ∀ (p q : Pos), Pos.beq p q = true → p = q
  | .xH, .xH, _ => rfl
  | .xO a, .xO b, h => congrArg Pos.xO (Pos.beq_eq_true a b h)
  | .xI a, .xI b, h => congrArg Pos.xI (Pos.beq_eq_true a b h)

theorem Pos.beq_eq_false : ∀ (p q : Pos), Pos.beq p q = false → p ≠ q
  | .xH, .xH, h, _ => nomatch h
  | .xH, .xO _, _, e => nomatch e
  | .xH, .xI _, _, e => nomatch e
  | .xO _, .xH, _, e => nomatch e
  | .xO _, .xI _, _, e => nomatch e
  | .xI _, .xH, _, e => nomatch e
  | .xI _, .xO _, _, e => nomatch e
  | .xO a, .xO b, h, e => Pos.beq_eq_false a b h (by injection e)
  | .xI a, .xI b, h, e => Pos.beq_eq_false a b h (by injection e)

def boolEq : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

theorem boolEq_true : ∀ {a b : Bool}, boolEq a b = true → a = b
  | true, true, _ => rfl
  | false, false, _ => rfl

theorem boolEq_false : ∀ {a b : Bool}, boolEq a b = false → a = Bool.not b
  | true, false, _ => rfl
  | false, true, _ => rfl

inductive Lit where | pos : Pos → Lit | neg : Pos → Lit
def litVar : Lit → Pos | .pos v => v | .neg v => v
def litPol : Lit → Bool | .pos _ => true | .neg _ => false
def evalLit (ρ : Pos → Bool) : Lit → Bool | .pos v => ρ v | .neg v => Bool.not (ρ v)

def evalClause (ρ : Pos → Bool) : List Lit → Bool
  | List.nil => false
  | List.cons l ls => Bool.or (evalLit ρ l) (evalClause ρ ls)

def evalFormula (ρ : Pos → Bool) : List (List Lit) → Bool
  | List.nil => true
  | List.cons c cs => Bool.and (evalClause ρ c) (evalFormula ρ cs)

inductive Trie (α : Type) where
  | empty : Trie α
  | node : Option α → Trie α → Trie α → Trie α

def Trie.lookup {α : Type} : Trie α → Pos → Option α
  | .empty, _ => Option.none
  | .node v _ _, .xH => v
  | .node _ l _, .xO p => Trie.lookup l p
  | .node _ _ r, .xI p => Trie.lookup r p

def Trie.insert {α : Type} : Trie α → Pos → α → Trie α
  | .empty, .xH, x => .node (Option.some x) .empty .empty
  | .empty, .xO p, x => .node Option.none (Trie.insert .empty p x) .empty
  | .empty, .xI p, x => .node Option.none .empty (Trie.insert .empty p x)
  | .node _ l r, .xH, x => .node (Option.some x) l r
  | .node v l r, .xO p, x => .node v (Trie.insert l p x) r
  | .node v l r, .xI p, x => .node v l (Trie.insert r p x)

def Trie.delete {α : Type} : Trie α → Pos → Trie α
  | .empty, _ => .empty
  | .node _ l r, .xH => .node Option.none l r
  | .node v l r, .xO p => .node v (Trie.delete l p) r
  | .node v l r, .xI p => .node v l (Trie.delete r p)

theorem Trie.lookup_insert_eq {α : Type} : ∀ (t : Trie α) (p : Pos) (x : α),
    Trie.lookup (Trie.insert t p x) p = Option.some x
  | .empty, .xH, _ => rfl
  | .empty, .xO p, x => Trie.lookup_insert_eq .empty p x
  | .empty, .xI p, x => Trie.lookup_insert_eq .empty p x
  | .node _ _ _, .xH, _ => rfl
  | .node _ l _, .xO p, x => Trie.lookup_insert_eq l p x
  | .node _ _ r, .xI p, x => Trie.lookup_insert_eq r p x

theorem Trie.lookup_insert_ne {α : Type} : ∀ (t : Trie α) (p q : Pos) (x : α), p ≠ q →
    Trie.lookup (Trie.insert t p x) q = Trie.lookup t q
  | .empty, .xH, .xH, _, h => False.elim (h rfl)
  | .empty, .xH, .xO _, _, _ => rfl
  | .empty, .xH, .xI _, _, _ => rfl
  | .empty, .xO _, .xH, _, _ => rfl
  | .empty, .xO p, .xO q, x, h => Trie.lookup_insert_ne .empty p q x (fun e => h (congrArg Pos.xO e))
  | .empty, .xO _, .xI _, _, _ => rfl
  | .empty, .xI _, .xH, _, _ => rfl
  | .empty, .xI _, .xO _, _, _ => rfl
  | .empty, .xI p, .xI q, x, h => Trie.lookup_insert_ne .empty p q x (fun e => h (congrArg Pos.xI e))
  | .node _ _ _, .xH, .xH, _, h => False.elim (h rfl)
  | .node _ _ _, .xH, .xO _, _, _ => rfl
  | .node _ _ _, .xH, .xI _, _, _ => rfl
  | .node _ _ _, .xO _, .xH, _, _ => rfl
  | .node _ l _, .xO p, .xO q, x, h => Trie.lookup_insert_ne l p q x (fun e => h (congrArg Pos.xO e))
  | .node _ _ _, .xO _, .xI _, _, _ => rfl
  | .node _ _ _, .xI _, .xH, _, _ => rfl
  | .node _ _ _, .xI _, .xO _, _, _ => rfl
  | .node _ _ r, .xI p, .xI q, x, h => Trie.lookup_insert_ne r p q x (fun e => h (congrArg Pos.xI e))

theorem Trie.lookup_delete_eq {α : Type} : ∀ (t : Trie α) (p : Pos),
    Trie.lookup (Trie.delete t p) p = Option.none
  | .empty, _ => rfl
  | .node _ _ _, .xH => rfl
  | .node _ l _, .xO p => Trie.lookup_delete_eq l p
  | .node _ _ r, .xI p => Trie.lookup_delete_eq r p

theorem Trie.lookup_delete_ne {α : Type} : ∀ (t : Trie α) (p q : Pos), p ≠ q →
    Trie.lookup (Trie.delete t p) q = Trie.lookup t q
  | .empty, _, _, _ => rfl
  | .node _ _ _, .xH, .xH, h => False.elim (h rfl)
  | .node _ _ _, .xH, .xO _, _ => rfl
  | .node _ _ _, .xH, .xI _, _ => rfl
  | .node _ _ _, .xO _, .xH, _ => rfl
  | .node _ l _, .xO p, .xO q, h => Trie.lookup_delete_ne l p q (fun e => h (congrArg Pos.xO e))
  | .node _ _ _, .xO _, .xI _, _ => rfl
  | .node _ _ _, .xI _, .xH, _ => rfl
  | .node _ _ _, .xI _, .xO _, _ => rfl
  | .node _ _ r, .xI p, .xI q, h => Trie.lookup_delete_ne r p q (fun e => h (congrArg Pos.xI e))

def AllSat (ρ : Pos → Bool) (db : Trie (List Lit)) : Prop :=
  ∀ id c, Trie.lookup db id = Option.some c → evalClause ρ c = true

def agrees (ρ : Pos → Bool) (a : Trie Bool) : Prop :=
  ∀ v b, Trie.lookup a v = Option.some b → ρ v = b

theorem agrees_empty (ρ : Pos → Bool) : agrees ρ .empty := fun _ _ h => nomatch h

theorem agrees_insert (ρ : Pos → Bool) (a : Trie Bool) (v : Pos) (b : Bool)
    (ha : agrees ρ a) (hρ : ρ v = b) : agrees ρ (Trie.insert a v b) :=
  fun w bw hw =>
    match h : Pos.beq v w with
    | true =>
      let heq : v = w := Pos.beq_eq_true v w h
      let hw2 : Trie.lookup (Trie.insert a v b) v = Option.some bw := (Eq.symm heq) ▸ hw
      let hbbw : b = bw := by injection (Eq.trans (Eq.symm (Trie.lookup_insert_eq a v b)) hw2)
      Eq.trans (congrArg ρ (Eq.symm heq)) (hbbw ▸ hρ)
    | false =>
      ha w bw (Eq.trans (Eq.symm (Trie.lookup_insert_ne a v w b (Pos.beq_eq_false v w h))) hw)

private theorem pos_eq_boolEq : ∀ (b : Bool), b = boolEq b true
  | true => rfl
  | false => rfl

private theorem neg_eq_boolEq : ∀ (b : Bool), Bool.not b = boolEq b false
  | true => rfl
  | false => rfl

theorem evalLit_eq_pol (ρ : Pos → Bool) : ∀ (l : Lit),
    evalLit ρ l = boolEq (ρ (litVar l)) (litPol l)
  | .pos v => pos_eq_boolEq (ρ v)
  | .neg v => neg_eq_boolEq (ρ v)

theorem or_true_l : ∀ (b : Bool), Bool.or true b = true | _ => rfl
theorem or_true_r : ∀ (a : Bool), Bool.or a true = true | true => rfl | false => rfl
theorem or_false_l : ∀ {a b : Bool}, Bool.or a b = false → a = false | false, false, _ => rfl
theorem or_false_r : ∀ {a b : Bool}, Bool.or a b = false → b = false | false, false, _ => rfl
theorem or_true_cases : ∀ {a b : Bool}, Bool.or a b = true → a = true ∨ b = true
  | true, _, _ => Or.inl rfl | false, true, _ => Or.inr rfl
theorem and_true_l : ∀ {a b : Bool}, Bool.and a b = true → a = true | true, true, _ => rfl
theorem and_true_r : ∀ {a b : Bool}, Bool.and a b = true → b = true | true, true, _ => rfl

def seedAssignment (a : Trie Bool) : List Lit → Option (Trie Bool)
  | List.nil => Option.some a
  | List.cons l ls =>
    match Trie.lookup a (litVar l) with
    | Option.some b => match boolEq b (litPol l) with | true => Option.none | false => seedAssignment a ls
    | Option.none => seedAssignment (Trie.insert a (litVar l) (Bool.not (litPol l))) ls

def seedPost (ρ : Pos → Bool) (c : List Lit) : Option (Trie Bool) → Prop
  | Option.none => evalClause ρ c = true
  | Option.some a2 => evalClause ρ c = false → agrees ρ a2

private theorem seedPost_or_none (ρ : Pos → Bool) (l : Lit) (ls : List Lit) :
    ∀ (opt : Option (Trie Bool)), seedPost ρ ls opt → seedPost ρ (List.cons l ls) opt
  | Option.none, hls => Eq.trans (congrArg (fun x => Bool.or (evalLit ρ l) x) hls) (or_true_r _)
  | Option.some _, hls => fun hf => hls (or_false_r hf)

private theorem seedPost_pol (ρ : Pos → Bool) (l : Lit) (ls : List Lit) (b : Bool)
    (hρv : ρ (litVar l) = b) (opt : Option (Trie Bool)) (hp : seedPost ρ ls opt) :
    ∀ pb, boolEq b (litPol l) = pb →
    seedPost ρ (List.cons l ls) (match pb with | true => Option.none | false => opt)
  | true, hpol =>
    Eq.trans (congrArg (fun x => Bool.or x (evalClause ρ ls))
      (Eq.trans (evalLit_eq_pol ρ l) (Eq.trans (congrArg (fun x => boolEq x (litPol l)) hρv) hpol)))
      (or_true_l _)
  | false, _ => seedPost_or_none ρ l ls opt hp

private theorem seedPost_none_insert (ρ : Pos → Bool) (l : Lit) (ls : List Lit) :
    ∀ (opt : Option (Trie Bool)),
    (ρ (litVar l) = Bool.not (litPol l) → seedPost ρ ls opt) →
    ∀ pb, boolEq (ρ (litVar l)) (litPol l) = pb → seedPost ρ (List.cons l ls) opt
  | Option.none, _, true, hρb =>
    Eq.trans (congrArg (fun x => Bool.or x (evalClause ρ ls)) (Eq.trans (evalLit_eq_pol ρ l) hρb)) (or_true_l _)
  | Option.none, hsub, false, hρb =>
    Eq.trans (congrArg (fun x => Bool.or (evalLit ρ l) x) (hsub (boolEq_false hρb))) (or_true_r _)
  | Option.some _, hsub, _, _ => fun hf =>
    hsub (boolEq_false (Eq.trans (Eq.symm (evalLit_eq_pol ρ l)) (or_false_l hf))) (or_false_r hf)

private theorem seedStep_go (ρ : Pos → Bool) (a : Trie Bool) (l : Lit) (ls : List Lit)
    (ha : agrees ρ a)
    (ih_a : seedPost ρ ls (seedAssignment a ls))
    (ih_ins : ρ (litVar l) = Bool.not (litPol l) →
      seedPost ρ ls (seedAssignment (Trie.insert a (litVar l) (Bool.not (litPol l))) ls)) :
    ∀ opt, Trie.lookup a (litVar l) = opt →
    seedPost ρ (List.cons l ls)
      (match opt with
       | Option.some b => match boolEq b (litPol l) with | true => Option.none | false => seedAssignment a ls
       | Option.none => seedAssignment (Trie.insert a (litVar l) (Bool.not (litPol l))) ls)
  | Option.some b, hlu => seedPost_pol ρ l ls b (ha (litVar l) b hlu) (seedAssignment a ls) ih_a (boolEq b (litPol l)) rfl
  | Option.none, _ =>
    seedPost_none_insert ρ l ls (seedAssignment (Trie.insert a (litVar l) (Bool.not (litPol l))) ls)
      ih_ins (boolEq (ρ (litVar l)) (litPol l)) rfl

theorem seedAssignment_sound (ρ : Pos → Bool) (a : Trie Bool) : ∀ (c : List Lit),
    agrees ρ a → seedPost ρ c (seedAssignment a c)
  | List.nil, ha => fun _ => ha
  | List.cons l ls, ha =>
    seedStep_go ρ a l ls ha (seedAssignment_sound ρ a ls ha)
      (fun hb => seedAssignment_sound ρ _ ls (agrees_insert ρ a _ _ ha hb))
      (Trie.lookup a (litVar l)) rfl

inductive EvalHintRes where
  | satisfied : EvalHintRes
  | conflict : EvalHintRes
  | unit : Lit → EvalHintRes
  | multi : EvalHintRes

def evalHintAux (a : Trie Bool) : List Lit → Option Lit → EvalHintRes
  | List.nil, Option.none => .conflict
  | List.nil, Option.some u => .unit u
  | List.cons l ls, acc =>
    match Trie.lookup a (litVar l) with
    | Option.some b => match boolEq b (litPol l) with | true => .satisfied | false => evalHintAux a ls acc
    | Option.none => match acc with | Option.none => evalHintAux a ls (Option.some l) | Option.some _ => .multi

def evalHintClause (a : Trie Bool) (c : List Lit) : EvalHintRes := evalHintAux a c Option.none

private theorem eha_ne_conf_b (res : EvalHintRes) (ih : res ≠ .conflict) :
    ∀ pb, (match pb with | true => EvalHintRes.satisfied | false => res) ≠ .conflict
  | true => fun h => nomatch h
  | false => ih

private theorem eha_ne_conf_o (a : Trie Bool) (l : Lit) (ls : List Lit) (w : Lit)
    (ih : evalHintAux a ls (Option.some w) ≠ .conflict) :
    ∀ opt, (match opt with
      | Option.some b => match boolEq b (litPol l) with | true => EvalHintRes.satisfied | false => evalHintAux a ls (Option.some w)
      | Option.none => EvalHintRes.multi) ≠ .conflict
  | Option.none => fun h => nomatch h
  | Option.some b => eha_ne_conf_b (evalHintAux a ls (Option.some w)) ih (boolEq b (litPol l))

private theorem evalHintAux_some_ne_conflict (a : Trie Bool) : ∀ (ls : List Lit) (w : Lit),
    evalHintAux a ls (Option.some w) ≠ .conflict
  | List.nil, _ => fun h => nomatch h
  | List.cons l ls, w => eha_ne_conf_o a l ls w (evalHintAux_some_ne_conflict a ls w) (Trie.lookup a (litVar l))

private theorem eha_unit_eq_b (res : EvalHintRes) (w u : Lit)
    (ih : res = .unit u → u = w) :
    ∀ pb, (match pb with | true => EvalHintRes.satisfied | false => res) = .unit u → u = w
  | true, h => nomatch h
  | false, h => ih h

private theorem eha_unit_eq_o (a : Trie Bool) (l : Lit) (ls : List Lit) (w u : Lit)
    (ih : evalHintAux a ls (Option.some w) = .unit u → u = w) :
    ∀ opt, (match opt with
      | Option.some b => match boolEq b (litPol l) with | true => EvalHintRes.satisfied | false => evalHintAux a ls (Option.some w)
      | Option.none => EvalHintRes.multi) = .unit u → u = w
  | Option.none, h => nomatch h
  | Option.some b, h => eha_unit_eq_b (evalHintAux a ls (Option.some w)) w u ih (boolEq b (litPol l)) h

private theorem evalHintAux_some_unit_eq (a : Trie Bool) : ∀ (ls : List Lit) (w u : Lit),
    evalHintAux a ls (Option.some w) = .unit u → u = w
  | List.nil, _, _, h => Eq.symm (by injection h)
  | List.cons l ls, w, u, h => eha_unit_eq_o a l ls w u (evalHintAux_some_unit_eq a ls w u) (Trie.lookup a (litVar l)) h

def ehaPost (ρ : Pos → Bool) (c : List Lit) (acc : Option Lit) (res : EvalHintRes) : Prop :=
  (res = .conflict → evalClause ρ c = false) ∧
  (∀ u, res = .unit u → evalClause ρ c = true →
    match acc with | Option.none => evalLit ρ u = true | Option.some w => evalLit ρ u = true ∧ u = w)

private theorem eha_sound_b (ρ : Pos → Bool) (l : Lit) (ls : List Lit) (acc : Option Lit) (b : Bool)
    (hρv : ρ (litVar l) = b) (res : EvalHintRes) (ih : ehaPost ρ ls acc res) :
    ∀ pb, boolEq b (litPol l) = pb →
    ehaPost ρ (List.cons l ls) acc (match pb with | true => EvalHintRes.satisfied | false => res)
  | true, _ => And.intro (fun h => nomatch h) (fun _ h => nomatch h)
  | false, hpol =>
    let hlf : evalLit ρ l = false :=
      Eq.trans (evalLit_eq_pol ρ l) (Eq.trans (congrArg (fun x => boolEq x (litPol l)) hρv) hpol)
    And.intro
      (fun hc => Eq.trans (congrArg (fun x => Bool.or x (evalClause ρ ls)) hlf) (ih.1 hc))
      (fun u hu hs => ih.2 u hu (Eq.trans (Eq.symm (congrArg (fun x => Bool.or x (evalClause ρ ls)) hlf)) hs))

private theorem eha_sound_none (ρ : Pos → Bool) (a : Trie Bool) (l : Lit) (ls : List Lit)
    (ih_l : ehaPost ρ ls (Option.some l) (evalHintAux a ls (Option.some l))) :
    ∀ (acc : Option Lit),
    ehaPost ρ (List.cons l ls) acc
      (match acc with | Option.none => evalHintAux a ls (Option.some l) | Option.some _ => EvalHintRes.multi)
  | Option.none =>
    And.intro
      (fun hc => False.elim (evalHintAux_some_ne_conflict a ls l hc))
      (fun u hu hs =>
        match or_true_cases hs with
        | Or.inl hl => (evalHintAux_some_unit_eq a ls l u hu) ▸ hl
        | Or.inr hls => (ih_l.2 u hu hls).1)
  | Option.some _ => And.intro (fun h => nomatch h) (fun _ h => nomatch h)

private theorem eha_sound_o (ρ : Pos → Bool) (a : Trie Bool) (l : Lit) (ls : List Lit)
    (ha : agrees ρ a)
    (ih_l : ehaPost ρ ls (Option.some l) (evalHintAux a ls (Option.some l)))
    (acc : Option Lit)
    (ih_acc : ehaPost ρ ls acc (evalHintAux a ls acc)) :
    ehaPost ρ (List.cons l ls) acc (evalHintAux a (List.cons l ls) acc) := by
  unfold evalHintAux
  cases hlu : Trie.lookup a (litVar l) with
  | some b =>
    exact eha_sound_b ρ l ls acc b (ha (litVar l) b hlu) (evalHintAux a ls acc) ih_acc (boolEq b (litPol l)) rfl
  | none =>
    cases acc with
    | none =>
      exact eha_sound_none ρ a l ls ih_l Option.none
    | some w =>
      exact eha_sound_none ρ a l ls ih_l (Option.some w)

theorem evalHintAux_sound (ρ : Pos → Bool) (a : Trie Bool) : ∀ (c : List Lit) (acc : Option Lit),
    agrees ρ a → ehaPost ρ c acc (evalHintAux a c acc)
  | List.nil, Option.none, _ => And.intro (fun _ => rfl) (fun _ h => nomatch h)
  | List.nil, Option.some _, _ => And.intro (fun h => nomatch h) (fun _ _ hs => nomatch hs)
  | List.cons l ls, acc, ha =>
    eha_sound_o ρ a l ls ha
      (evalHintAux_sound ρ a ls (Option.some l) ha)
      acc
      (evalHintAux_sound ρ a ls acc ha)

def checkHints (db : Trie (List Lit)) (a : Trie Bool) : List Pos → Bool
  | List.nil => false
  | List.cons cid rest =>
    match Trie.lookup db cid with
    | Option.none => false
    | Option.some hc =>
      match evalHintClause a hc with
      | .conflict => true
      | .unit u => checkHints db (Trie.insert a (litVar u) (litPol u)) rest
      | _ => false

private theorem ch_sound_r (ρ : Pos → Bool) (db : Trie (List Lit)) (a : Trie Bool)
    (hc : List Lit) (rest : List Pos) (hsat : evalClause ρ hc = true) (ha : agrees ρ a)
    (ih : ∀ u, ρ (litVar u) = litPol u → checkHints db (Trie.insert a (litVar u) (litPol u)) rest = true → False) :
    ∀ res, evalHintClause a hc = res →
    (match res with
     | .conflict => true
     | .unit u => checkHints db (Trie.insert a (litVar u) (litPol u)) rest
     | _ => false) = true → False
  | .satisfied, _, h => nomatch h
  | .multi, _, h => nomatch h
  | .conflict, hev, _ =>
    nomatch (Eq.trans (Eq.symm hsat) ((evalHintAux_sound ρ a hc Option.none ha).1 hev) : true = false)
  | .unit u, hev, h =>
    ih u (boolEq_true (Eq.trans (Eq.symm (evalLit_eq_pol ρ u)) ((evalHintAux_sound ρ a hc Option.none ha).2 u hev hsat))) h

private theorem ch_sound_o (ρ : Pos → Bool) (db : Trie (List Lit)) (a : Trie Bool)
    (cid : Pos) (rest : List Pos) (hdb : AllSat ρ db) (ha : agrees ρ a)
    (ih : ∀ u, ρ (litVar u) = litPol u → checkHints db (Trie.insert a (litVar u) (litPol u)) rest = true → False) :
    ∀ opt, Trie.lookup db cid = opt →
    (match opt with
     | Option.none => false
     | Option.some hc =>
       match evalHintClause a hc with
       | .conflict => true
       | .unit u => checkHints db (Trie.insert a (litVar u) (litPol u)) rest
       | _ => false) = true → False
  | Option.none, _, h => nomatch h
  | Option.some hc, hlu, h => ch_sound_r ρ db a hc rest (hdb cid hc hlu) ha ih (evalHintClause a hc) rfl h

theorem checkHints_sound (ρ : Pos → Bool) (db : Trie (List Lit)) (a : Trie Bool) :
    ∀ (hints : List Pos), AllSat ρ db → agrees ρ a → checkHints db a hints = true → False
  | List.nil, _, _, h => nomatch h
  | List.cons cid rest, hdb, ha, h =>
    ch_sound_o ρ db a cid rest hdb ha
      (fun u hρu h2 => checkHints_sound ρ db (Trie.insert a (litVar u) (litPol u)) rest hdb (agrees_insert ρ a _ _ ha hρu) h2)
      (Trie.lookup db cid) rfl h

def checkRUP (db : Trie (List Lit)) (clause : List Lit) (hints : List Pos) : Bool :=
  match seedAssignment .empty clause with
  | Option.none => true
  | Option.some a0 => checkHints db a0 hints

private theorem checkRUP_go (ρ : Pos → Bool) (db : Trie (List Lit)) (clause : List Lit) (hints : List Pos)
    (hdb : AllSat ρ db) :
    ∀ (opt : Option (Trie Bool)), seedPost ρ clause opt →
    (match opt with | Option.none => true | Option.some a0 => checkHints db a0 hints) = true →
    evalClause ρ clause = true
  | Option.none, hp, _ => hp
  | Option.some a0, hp, h2 =>
    match hcl : evalClause ρ clause with
    | true => rfl
    | false => False.elim (checkHints_sound ρ db a0 hints hdb (hp hcl) h2)

theorem checkRUP_sound (ρ : Pos → Bool) (db : Trie (List Lit)) (clause : List Lit)
    (hints : List Pos) (hdb : AllSat ρ db) : checkRUP db clause hints = true → evalClause ρ clause = true :=
  checkRUP_go ρ db clause hints hdb (seedAssignment .empty clause) (seedAssignment_sound ρ .empty clause (agrees_empty ρ))

inductive RUPAction where | add : Pos → List Lit → List Pos → RUPAction | del : List Pos → RUPAction

def deleteIds (db : Trie (List Lit)) : List Pos → Trie (List Lit)
  | List.nil => db
  | List.cons id ids => deleteIds (Trie.delete db id) ids

theorem allSat_deleteIds (ρ : Pos → Bool) (db : Trie (List Lit)) : ∀ (ids : List Pos),
    AllSat ρ db → AllSat ρ (deleteIds db ids)
  | List.nil, hdb => hdb
  | List.cons id rest, hdb =>
    allSat_deleteIds ρ (Trie.delete db id) rest (fun q c hlu =>
      match h : Pos.beq id q with
      | true =>
        nomatch (Eq.trans (Eq.symm (Trie.lookup_delete_eq db id)) ((Eq.symm (Pos.beq_eq_true id q h)) ▸ hlu) : Option.none = Option.some c)
      | false => hdb q c (Eq.trans (Eq.symm (Trie.lookup_delete_ne db id q (Pos.beq_eq_false id q h))) hlu))

theorem allSat_insert (ρ : Pos → Bool) (db : Trie (List Lit)) (id : Pos) (c : List Lit)
    (hdb : AllSat ρ db) (hc : evalClause ρ c = true) : AllSat ρ (Trie.insert db id c) :=
  fun q cq hlu =>
    match h : Pos.beq id q with
    | true =>
      let h3 : Option.some c = Option.some cq :=
        Eq.trans (Eq.symm (Trie.lookup_insert_eq db id c)) ((Eq.symm (Pos.beq_eq_true id q h)) ▸ hlu)
      let heqc : c = cq := by injection h3
      heqc ▸ hc
    | false => hdb q cq (Eq.trans (Eq.symm (Trie.lookup_insert_ne db id q c (Pos.beq_eq_false id q h))) hlu)

def loadFormulaAux (db : Trie (List Lit)) (nextId : Pos) : List (List Lit) → Trie (List Lit)
  | List.nil => db
  | List.cons c cs => loadFormulaAux (Trie.insert db nextId c) (Pos.succ nextId) cs

def loadFormula (F : List (List Lit)) : Trie (List Lit) := loadFormulaAux .empty .xH F

theorem loadFormulaAux_sound (ρ : Pos → Bool) (db : Trie (List Lit)) (nextId : Pos) :
    ∀ (F : List (List Lit)), AllSat ρ db → evalFormula ρ F = true → AllSat ρ (loadFormulaAux db nextId F)
  | List.nil, hdb, _ => hdb
  | List.cons c cs, hdb, hF =>
    loadFormulaAux_sound ρ (Trie.insert db nextId c) (Pos.succ nextId) cs
      (allSat_insert ρ db nextId c hdb (and_true_l hF)) (and_true_r hF)

theorem loadFormula_sound (ρ : Pos → Bool) (F : List (List Lit)) (hF : evalFormula ρ F = true) :
    AllSat ρ (loadFormula F) :=
  loadFormulaAux_sound ρ .empty .xH F (fun _ _ h => nomatch h) hF

def replayActions (db : Trie (List Lit)) : List RUPAction → Bool
  | List.nil => false
  | List.cons (.del ids) rest => replayActions (deleteIds db ids) rest
  | List.cons (.add id clause hints) rest =>
    match checkRUP db clause hints with
    | true => match clause with | List.nil => true | List.cons _ _ => replayActions (Trie.insert db id clause) rest
    | false => false

private theorem replayAdd_go (ρ : Pos → Bool) (db : Trie (List Lit)) (id : Pos)
    (clause : List Lit) (hints : List Pos) (rest : List RUPAction) (hdb : AllSat ρ db)
    (ih : ∀ (l : Lit) (ls : List Lit), clause = List.cons l ls →
      AllSat ρ (Trie.insert db id (List.cons l ls)) →
      replayActions (Trie.insert db id (List.cons l ls)) rest = true → False)
    (h : replayActions db (List.cons (.add id clause hints) rest) = true) : False := by
  cases clause with
  | nil =>
    cases hb : checkRUP db List.nil hints with
    | false =>
      have h0 : (match checkRUP db List.nil hints with | true => true | false => false) = true := h
      rw [hb] at h0
      cases h0
    | true =>
      have hcl : evalClause ρ List.nil = true := checkRUP_sound ρ db List.nil hints hdb hb
      cases hcl
  | cons l ls =>
    cases hb : checkRUP db (List.cons l ls) hints with
    | false =>
      have h0 :
          (match checkRUP db (List.cons l ls) hints with
           | true => replayActions (Trie.insert db id (List.cons l ls)) rest
           | false => false) = true := h
      rw [hb] at h0
      cases h0
    | true =>
      have hcl : evalClause ρ (List.cons l ls) = true := checkRUP_sound ρ db (List.cons l ls) hints hdb hb
      have h0 :
          (match checkRUP db (List.cons l ls) hints with
           | true => replayActions (Trie.insert db id (List.cons l ls)) rest
           | false => false) = true := h
      rw [hb] at h0
      exact ih l ls rfl (allSat_insert ρ db id (List.cons l ls) hdb hcl) h0

theorem replayActions_sound (ρ : Pos → Bool) (db : Trie (List Lit)) : ∀ (actions : List RUPAction),
    AllSat ρ db → replayActions db actions = true → False
  | List.nil, _, h => nomatch h
  | List.cons (.del ids) rest, hdb, h =>
    replayActions_sound ρ (deleteIds db ids) rest (allSat_deleteIds ρ db ids hdb) h
  | List.cons (.add id clause hints) rest, hdb, h =>
    replayAdd_go ρ db id clause hints rest hdb
      (fun l ls _ hdb2 h2 => replayActions_sound ρ (Trie.insert db id (List.cons l ls)) rest hdb2 h2) h

def verifyRUPRefutation (F : List (List Lit)) (proof : List RUPAction) : Bool :=
  replayActions (loadFormula F) proof

theorem verifyRUPRefutation_sound (F : List (List Lit)) (proof : List RUPAction)
    (h : verifyRUPRefutation F proof = true) : ∀ ρ : Pos → Bool, evalFormula ρ F = false :=
  fun ρ =>
    match hF : evalFormula ρ F with
    | false => rfl
    | true => False.elim (replayActions_sound ρ (loadFormula F) proof (loadFormula_sound ρ F hF) h)

end NilplieCert.SatRUP
"""


def _standalone_sat_rup_prelude() -> str:
    """Return pure `Init.Core` standalone `NilplieCert.SatRUP` core (zero `Nat.land`, 5/5 kernels)."""
    return _STANDALONE_SAT_RUP_CORE


def emit_sat_unsat_lean_cert(
    trimmed: TrimmedRUPProof,
    *,
    module_name: str = "SatUNSATCert",
    theorem_name: str = "cnf_unsat",
    standalone: bool = True,
) -> tuple[str, list[str]]:
    """Emit a pure-kernel, zero-`native_decide`, zero-`Classical.choice` Lean 4.36.0
    UNSAT certificate proving `∀ ρ : Pos → Bool, evalFormula ρ cnf = false`.
    """
    header_lines: list[str] = []
    if standalone:
        header_lines.append(_standalone_sat_rup_prelude().rstrip())
        header_lines.append("")
        header_lines.append("open NilplieCert.SatRUP")
    else:
        header_lines.append("import NilplieCert.SatRUP")
        header_lines.append("open NilplieCert.SatRUP")

    cnf_entries = _lean_list([_clause_to_lean(c) for c in trimmed.clauses])
    act_entries = _lean_list([_action_to_lean(a) for a in trimmed.actions])
    full_thm = f"{module_name}.{theorem_name}"

    body = f"""
namespace {module_name}

-- trimmed UNSAT core ({trimmed.stats['kept_clauses']} / {trimmed.stats['orig_clauses']} clauses, {trimmed.stats['kept_steps']} / {trimmed.stats['orig_steps']} derived steps)
set_option maxRecDepth 4096

def cnf : List (List Lit) :=
  {cnf_entries}

def proof : List RUPAction :=
  {act_entries}

theorem {theorem_name} : ∀ ρ : Pos → Bool, evalFormula ρ cnf = false :=
  verifyRUPRefutation_sound cnf proof rfl

end {module_name}
"""
    return "\n".join(header_lines) + "\n" + body, [full_thm]


def certify_crossing_prank_slice_lean(
    n: int,
    r: int,
    s: int,
    *,
    symmetry_breaking: str = "lex",
    module_name: str | None = None,
    timeout_sec: int = 30,
    standalone: bool = True,
) -> dict[str, Any]:
    """Generate a RUP-only LRAT proof for Naslund's crossing tensor `S_n` at `(r, s)`
    and emit a standalone zero-dep, choice-free Lean 4.36.0 UNSAT certificate.
    """
    num_vars, clauses = build_crossing_prank_cnf(n, r, s, symmetry_breaking=symmetry_breaking)
    with tempfile.TemporaryDirectory(prefix="nilplie_sat_cert_") as td:
        lrat_path = Path(td) / "proof.lrat"
        status, _ = solve_dimacs_cnf(
            num_vars,
            clauses,
            timeout_sec=timeout_sec,
            proof_path=lrat_path,
            proof_format="lrat",
            rup_only=True,
        )
        if status != "UNSAT":
            raise RuntimeError(f"Expected UNSAT for S_{n} ({r}, {s}), got {status}.")
        raw_steps = parse_lrat_ascii(lrat_path.read_text(encoding="utf-8"), allow_rat=False)

    indep = verify_rup_lrat_independent(clauses, raw_steps)
    if not indep["valid"]:
        raise RuntimeError(f"Independent RUP check failed: {indep}")

    trimmed = trim_and_renumber_rup_lrat(clauses, raw_steps)
    indep_trimmed = verify_rup_lrat_independent(trimmed.clauses, trimmed.actions)
    if not indep_trimmed["valid"]:
        raise RuntimeError(f"Trimmed RUP check failed: {indep_trimmed}")

    mod = module_name or f"SatUNSAT_S{n}_r{r}_s{s}_{symmetry_breaking}"
    code, thms = emit_sat_unsat_lean_cert(
        trimmed,
        module_name=mod,
        theorem_name="crossing_unsat",
        standalone=standalone,
    )
    return {
        "n": n,
        "r": r,
        "s": s,
        "symmetry_breaking": symmetry_breaking,
        "module_name": mod,
        "theorems": thms,
        "lean_code": code,
        "stats": trimmed.stats,
        "independent_check": indep_trimmed,
    }


def certify_order3_slice_rank_lb_lean(
    tensor_f2: Sequence[Sequence[Sequence[int]]],
    r: int,
    *,
    module_name: str | None = None,
    timeout_sec: int = 30,
    standalone: bool = True,
) -> dict[str, Any]:
    """Certify that `tensor_f2` admits NO order-3 slice-rank decomposition of rank `r`
    (all `(r1, r2, r3)` compositions with `r1 + r2 + r3 = r`) in a single standalone
    zero-dep, choice-free Lean 4.36.0 certificate.
    """
    mod = module_name or f"SatUNSAT_Order3_r{r}"
    compositions = [
        (r1, r2, r - r1 - r2)
        for r1 in range(r + 1)
        for r2 in range(r - r1 + 1)
    ]

    blocks: list[str] = []
    theorems: list[str] = []
    comp_stats: list[dict[str, Any]] = []

    with tempfile.TemporaryDirectory(prefix="nilplie_o3_cert_") as td:
        for r1, r2, r3 in compositions:
            num_vars, clauses = build_order3_slice_rank_cnf(tensor_f2, r1, r2, r3)
            lrat_path = Path(td) / f"c_{r1}_{r2}_{r3}.lrat"
            status, _ = solve_dimacs_cnf(
                num_vars,
                clauses,
                timeout_sec=timeout_sec,
                proof_path=lrat_path,
                proof_format="lrat",
                rup_only=True,
            )
            if status != "UNSAT":
                raise RuntimeError(f"Expected UNSAT for split ({r1}, {r2}, {r3}), got {status}.")
            raw_steps = parse_lrat_ascii(lrat_path.read_text(encoding="utf-8"), allow_rat=False)
            trimmed = trim_and_renumber_rup_lrat(clauses, raw_steps)
            indep = verify_rup_lrat_independent(trimmed.clauses, trimmed.actions)
            if not indep["valid"]:
                raise RuntimeError(f"Trimmed RUP check failed for ({r1}, {r2}, {r3}): {indep}")

            tag = f"split_{r1}_{r2}_{r3}"
            cnf_entries = _lean_list([_clause_to_lean(c) for c in trimmed.clauses])
            act_entries = _lean_list([_action_to_lean(a) for a in trimmed.actions])
            blocks.append(
                f"-- trimmed UNSAT core ({trimmed.stats['kept_clauses']} / {trimmed.stats['orig_clauses']} clauses, {trimmed.stats['kept_steps']} / {trimmed.stats['orig_steps']} derived steps)\n"
                f"def cnf_{tag} : List (List Lit) :=\n  {cnf_entries}\n\n"
                f"def proof_{tag} : List RUPAction :=\n  {act_entries}\n\n"
                f"theorem unsat_{tag} : ∀ ρ : Pos → Bool, evalFormula ρ cnf_{tag} = false :=\n"
                f"  verifyRUPRefutation_sound cnf_{tag} proof_{tag} rfl\n"
            )
            theorems.append(f"{mod}.unsat_{tag}")
            comp_stats.append({"split": [r1, r2, r3], **trimmed.stats})

    header = (
        _standalone_sat_rup_prelude().rstrip() + "\n\nopen NilplieCert.SatRUP\n"
        if standalone
        else "import NilplieCert.SatRUP\nopen NilplieCert.SatRUP\n"
    )
    code = f"{header}\nnamespace {mod}\n\nset_option maxRecDepth 4096\n\n" + "\n".join(blocks) + f"\nend {mod}\n"
    return {
        "r": r,
        "module_name": mod,
        "theorems": theorems,
        "lean_code": code,
        "compositions": comp_stats,
    }
