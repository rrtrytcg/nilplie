"""Exact sparse multivariate polynomial identity & Hilbert Nullstellensatz certificates.

Pure stdlib + ``flint`` (``fmpz_mat`` / ``nmod_mat``), strictly zero-float.
Emits standalone zero-axiom (``[]``), 5/5-paranoid-kernel Lean 4.36.0 certificates
using only ``prelude`` + ``import Init.Core`` (zero ``Nat`` / ``Int`` / ``Mathlib``).
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any

from flint import fmpz_mat, nmod_mat

Monomial = tuple[int, ...]
PolyDict = dict[Monomial, int]


# ---------------------------------------------------------------------------
# Exact sparse multivariate polynomial arithmetic (ZZ[x_1, ..., x_n])
# ---------------------------------------------------------------------------


def _mon_mul(m1: Monomial, m2: Monomial) -> Monomial:
    return tuple(sorted(m1 + m2))


def _pos_cmp_key(p: int) -> list[int]:
    """Compare positive integers using the same binary `Pos.cmp` order as Lean."""
    # Lean's Pos.cmpAux compares LSB-first with accumulator updated on mismatch,
    # which is equivalent to comparing reversed binary representations? No:
    # cmpAux acc (.xO p) (.xO q) = cmpAux acc p q
    # cmpAux acc (.xO p) (.xI q) = cmpAux .lt p q
    # cmpAux acc (.xI p) (.xO q) = cmpAux .gt p q
    # That is literally MSB-first comparison of bit strings (identical to integer order!).
    # Wait: .xH < .xO _ and .xH < .xI _, so length determines order first, then MSB->LSB.
    # For positive integers, that IS standard Python integer order `<`!
    return [p]


def _mon_cmp(m1: Monomial, m2: Monomial) -> int:
    """Exact match for Lean's `monCmp` (lexicographic on sorted `List Pos`)."""
    n = min(len(m1), len(m2))
    for i in range(n):
        if m1[i] < m2[i]:
            return -1
        if m1[i] > m2[i]:
            return 1
    if len(m1) < len(m2):
        return -1
    if len(m1) > len(m2):
        return 1
    return 0


def poly_canonical(p: PolyDict) -> PolyDict:
    return {m: c for m, c in p.items() if c != 0}


def poly_is_zero(p: PolyDict) -> bool:
    return all(c == 0 for c in p.values())


def poly_deg(p: PolyDict) -> int:
    degs = [len(m) for m, c in p.items() if c != 0]
    return max(degs) if degs else -1


def poly_const(c: int) -> PolyDict:
    return {(): c} if c != 0 else {}


def poly_var(v: int) -> PolyDict:
    if v < 1:
        raise ValueError(f"Variable index must be >= 1, got {v}.")
    return {(v,): 1}


def poly_scale(p: PolyDict, k: int) -> PolyDict:
    if k == 0:
        return {}
    return {m: c * k for m, c in p.items() if c != 0}


def poly_add(p: PolyDict, q: PolyDict) -> PolyDict:
    out: PolyDict = {}
    for m, c in p.items():
        if c != 0:
            out[m] = out.get(m, 0) + c
    for m, c in q.items():
        if c != 0:
            out[m] = out.get(m, 0) + c
    return {m: c for m, c in out.items() if c != 0}


def poly_sub(p: PolyDict, q: PolyDict) -> PolyDict:
    return poly_add(p, poly_scale(q, -1))


def poly_mul(p: PolyDict, q: PolyDict) -> PolyDict:
    if not p or not q:
        return {}
    out: PolyDict = {}
    for m1, c1 in p.items():
        if c1 == 0:
            continue
        for m2, c2 in q.items():
            if c2 == 0:
                continue
            mm = _mon_mul(m1, m2)
            out[mm] = out.get(mm, 0) + c1 * c2
    return {m: c for m, c in out.items() if c != 0}


def poly_pow(p: PolyDict, e: int) -> PolyDict:
    if e < 0:
        raise ValueError(f"Exponent must be >= 0, got {e}.")
    res: PolyDict = {(): 1}
    base = poly_canonical(p)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        e >>= 1
        if e > 0:
            base = poly_mul(base, base)
    return res


def poly_lincomb(hs: Sequence[PolyDict], fs: Sequence[PolyDict]) -> PolyDict:
    if len(hs) != len(fs):
        raise ValueError(f"Length mismatch: {len(hs)} cofactors vs {len(fs)} generators.")
    out: PolyDict = {}
    for h, f in zip(hs, fs):
        if h and f:
            out = poly_add(out, poly_mul(h, f))
    return out


# ---------------------------------------------------------------------------
# Pure recursive-descent polynomial parser (zero eval)
# ---------------------------------------------------------------------------


def _tokenize_poly(expr: str) -> list[tuple[str, str]]:
    tokens: list[tuple[str, str]] = []
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch.isspace():
            i += 1
        elif ch.isdigit():
            j = i
            while j < n and expr[j].isdigit():
                j += 1
            tokens.append(("INT", expr[i:j]))
            i = j
        elif ch.isalpha() or ch == "_":
            j = i
            while j < n and (expr[j].isalnum() or expr[j] == "_"):
                j += 1
            tokens.append(("IDENT", expr[i:j]))
            i = j
        elif ch in "+-*^()":
            tokens.append((ch, ch))
            i += 1
        else:
            raise ValueError(f"Unexpected character {ch!r} at position {i} in polynomial {expr!r}.")
    return tokens


def parse_poly_expr(expr: str, var_map: dict[str, int]) -> PolyDict:
    """Parse a polynomial expression over ``Z`` into a canonical ``PolyDict`` (zero ``eval``)."""
    tokens = _tokenize_poly(expr)
    if not tokens:
        raise ValueError("Empty polynomial expression.")
    pos = [0]

    def peek() -> tuple[str, str] | None:
        return tokens[pos[0]] if pos[0] < len(tokens) else None

    def consume(expected: str | None = None) -> tuple[str, str]:
        tok = peek()
        if tok is None:
            raise ValueError(f"Unexpected end of polynomial expression {expr!r}.")
        if expected is not None and tok[0] != expected:
            raise ValueError(f"Expected {expected!r}, got {tok[1]!r} in {expr!r}.")
        pos[0] += 1
        return tok

    def parse_expr() -> PolyDict:
        node = parse_term()
        while True:
            tok = peek()
            if tok is not None and tok[0] == "+":
                consume("+")
                node = poly_add(node, parse_term())
            elif tok is not None and tok[0] == "-":
                consume("-")
                node = poly_sub(node, parse_term())
            else:
                break
        return node

    def parse_term() -> PolyDict:
        node = parse_unary()
        while True:
            tok = peek()
            if tok is not None and tok[0] == "*":
                consume("*")
                node = poly_mul(node, parse_unary())
            else:
                break
        return node

    def parse_unary() -> PolyDict:
        tok = peek()
        if tok is not None and tok[0] == "+":
            consume("+")
            return parse_unary()
        if tok is not None and tok[0] == "-":
            consume("-")
            return poly_scale(parse_unary(), -1)
        return parse_power()

    def parse_power() -> PolyDict:
        base = parse_atom()
        tok = peek()
        if tok is not None and tok[0] == "^":
            consume("^")
            exp_tok = consume("INT")
            exp = int(exp_tok[1])
            return poly_pow(base, exp)
        return base

    def parse_atom() -> PolyDict:
        tok = peek()
        if tok is None:
            raise ValueError(f"Unexpected end of polynomial expression {expr!r}.")
        if tok[0] == "INT":
            consume("INT")
            return poly_const(int(tok[1]))
        if tok[0] == "IDENT":
            name = consume("IDENT")[1]
            if name not in var_map:
                raise ValueError(f"Unknown variable {name!r} in polynomial {expr!r}. Known: {sorted(var_map)}")
            return poly_var(var_map[name])
        if tok[0] == "(":
            consume("(")
            node = parse_expr()
            consume(")")
            return node
        raise ValueError(f"Unexpected token {tok[1]!r} in polynomial {expr!r}.")

    result = parse_expr()
    if pos[0] != len(tokens):
        raise ValueError(f"Trailing tokens starting at {tokens[pos[0]][1]!r} in {expr!r}.")
    return result


# ---------------------------------------------------------------------------
# Certificate dataclasses
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class NullstellensatzCert:
    num_vars: int
    degree: int
    prime: int  # 0 for ZZ (universal over rings with c != 0), prime p >= 2 for char p
    scale_c: int  # > 0 when prime == 0; always 1 when prime >= 2
    generators: tuple[PolyDict, ...]
    cofactors: tuple[PolyDict, ...]
    mod_p_quotient: PolyDict  # empty when prime == 0


@dataclass(frozen=True)
class IdealMembershipCert:
    num_vars: int
    degree: int
    prime: int
    scale_c: int
    target: PolyDict
    generators: tuple[PolyDict, ...]
    cofactors: tuple[PolyDict, ...]
    mod_p_quotient: PolyDict


# ---------------------------------------------------------------------------
# Degree-bounded Macaulay cofactor solver (FLINT exact fmpz_mat / nmod_mat)
# ---------------------------------------------------------------------------


def _enum_monomials(num_vars: int, max_deg: int) -> list[Monomial]:
    """Enumerate all sorted monomial tuples of total degree <= ``max_deg``."""
    out: list[Monomial] = [()]

    def rec(start_v: int, rem: int, cur: list[int]) -> None:
        if rem == 0:
            return
        for v in range(start_v, num_vars + 1):
            cur.append(v)
            out.append(tuple(cur))
            rec(v, rem - 1, cur)
            cur.pop()

    rec(1, max_deg, [])
    return out


def _is_prime_int(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def _center_mod_p(v: int, p: int) -> int:
    v = v % p
    return v - p if v > p // 2 else v


def _solve_macaulay(
    target: PolyDict,
    generators: Sequence[PolyDict],
    *,
    num_vars: int,
    max_deg: int,
    p: int,
) -> tuple[int, int, tuple[PolyDict, ...], PolyDict] | None:
    """Solve ``sum h_i * f_i = c * target`` (``p == 0``) or ``sum h_i * f_i + p * q = target`` (``p >= 2``)."""
    if p != 0 and not _is_prime_int(p):
        raise ValueError(f"Characteristic p must be 0 or a prime >= 2, got {p}.")
    if num_vars < 1:
        raise ValueError(f"num_vars must be >= 1, got {num_vars}.")

    gens = tuple(poly_canonical(f) for f in generators)
    tgt = poly_canonical(target)
    if not tgt:
        return (0, 1, tuple({} for _ in gens), {})

    gen_degs = [poly_deg(f) for f in gens]
    min_gen_deg = max((d for d in gen_degs if d >= 0), default=0)
    tgt_deg = max(0, poly_deg(tgt))
    start_deg = max(min_gen_deg, tgt_deg)
    if start_deg > max_deg:
        return None

    for total_deg in range(start_deg, max_deg + 1):
        # Collect cofactor monomials per generator
        col_specs: list[tuple[int, Monomial]] = []
        row_index: dict[Monomial, int] = {}
        rows_data: list[tuple[int, int, int]] = []  # (row, col, coeff)

        for m in tgt:
            if m not in row_index:
                row_index[m] = len(row_index)

        for gi, (f, fd) in enumerate(zip(gens, gen_degs)):
            if fd < 0 or fd > total_deg:
                continue
            cof_mons = _enum_monomials(num_vars, total_deg - fd)
            for cm in cof_mons:
                col = len(col_specs)
                col_specs.append((gi, cm))
                for fm, fc in f.items():
                    pm = _mon_mul(cm, fm)
                    r = row_index.get(pm)
                    if r is None:
                        r = len(row_index)
                        row_index[pm] = r
                    rows_data.append((r, col, fc))

        n_rows = len(row_index)
        n_cols = len(col_specs)
        if n_cols == 0:
            continue

        if p == 0:
            aug_rows = [[0] * (n_cols + 1) for _ in range(n_rows)]
            for r, col, fc in rows_data:
                aug_rows[r][col] += fc
            for m, tc in tgt.items():
                aug_rows[row_index[m]][n_cols] = tc

            mat = fmpz_mat(aug_rows)
            rref_mat, den_f, rank = mat.rref()
            den = int(den_f)
            sign_flip = -1 if den < 0 else 1
            if den < 0:
                den = -den

            inconsistent = False
            pivot_cols: list[tuple[int, int]] = []
            for r in range(rank):
                pcol = -1
                for c in range(n_cols + 1):
                    if int(rref_mat[r, c]) != 0:
                        pcol = c
                        break
                if pcol == n_cols:
                    inconsistent = True
                    break
                if pcol >= 0:
                    pivot_cols.append((r, pcol))
            if inconsistent:
                continue

            sol_num = [0] * n_cols
            for r, pcol in pivot_cols:
                sol_num[pcol] = sign_flip * int(rref_mat[r, n_cols])

            g = math.gcd(den, *[abs(x) for x in sol_num])
            if g <= 0:
                continue
            scale_c = den // g
            cof_dicts: list[PolyDict] = [{} for _ in gens]
            for col, (gi, cm) in enumerate(col_specs):
                val = sol_num[col] // g
                if val != 0:
                    cof_dicts[gi][cm] = cof_dicts[gi].get(cm, 0) + val
            cofactors = tuple(poly_canonical(d) for d in cof_dicts)
            return (total_deg, scale_c, cofactors, {})

        # Modular solve over F_p
        aug_rows_p = [[0] * (n_cols + 1) for _ in range(n_rows)]
        for r, col, fc in rows_data:
            aug_rows_p[r][col] = (aug_rows_p[r][col] + fc) % p
        for m, tc in tgt.items():
            aug_rows_p[row_index[m]][n_cols] = tc % p

        mat_p = nmod_mat(aug_rows_p, p)
        rref_p, rank_p = mat_p.rref()

        inconsistent_p = False
        pivot_cols_p: list[tuple[int, int]] = []
        for r in range(rank_p):
            pcol = -1
            for c in range(n_cols + 1):
                if int(rref_p[r, c]) != 0:
                    pcol = c
                    break
            if pcol == n_cols:
                inconsistent_p = True
                break
            if pcol >= 0:
                pivot_cols_p.append((r, pcol))
        if inconsistent_p:
            continue

        cof_dicts_p: list[PolyDict] = [{} for _ in gens]
        for r, pcol in pivot_cols_p:
            val = _center_mod_p(int(rref_p[r, n_cols]), p)
            if val != 0:
                gi, cm = col_specs[pcol]
                cof_dicts_p[gi][cm] = cof_dicts_p[gi].get(cm, 0) + val
        cofactors_p = tuple(poly_canonical(d) for d in cof_dicts_p)
        diff = poly_sub(tgt, poly_lincomb(cofactors_p, gens))
        q_dict: PolyDict = {}
        for m, dc in diff.items():
            if dc % p != 0:
                raise RuntimeError(f"Internal error: coefficient {dc} at {m} not divisible by {p}.")
            q_dict[m] = dc // p
        return (total_deg, 1, cofactors_p, poly_canonical(q_dict))

    return None


def find_nullstellensatz_cert(
    polys: Sequence[PolyDict],
    *,
    num_vars: int,
    max_deg: int = 6,
    p: int = 0,
) -> NullstellensatzCert | None:
    """Find a degree-bounded Hilbert Nullstellensatz certificate for ``polys``."""
    sol = _solve_macaulay({(): 1}, polys, num_vars=num_vars, max_deg=max_deg, p=p)
    if sol is None:
        return None
    deg, scale_c, cofactors, q = sol
    return NullstellensatzCert(
        num_vars=num_vars,
        degree=deg,
        prime=p,
        scale_c=scale_c,
        generators=tuple(poly_canonical(f) for f in polys),
        cofactors=cofactors,
        mod_p_quotient=q,
    )


def find_ideal_membership_cert(
    target_g: PolyDict,
    polys: Sequence[PolyDict],
    *,
    num_vars: int,
    max_deg: int = 6,
    p: int = 0,
) -> IdealMembershipCert | None:
    """Find a degree-bounded scaled ideal membership certificate ``sum h_i f_i = c * target_g``."""
    sol = _solve_macaulay(target_g, polys, num_vars=num_vars, max_deg=max_deg, p=p)
    if sol is None:
        return None
    deg, scale_c, cofactors, q = sol
    return IdealMembershipCert(
        num_vars=num_vars,
        degree=deg,
        prime=p,
        scale_c=scale_c,
        target=poly_canonical(target_g),
        generators=tuple(poly_canonical(f) for f in polys),
        cofactors=cofactors,
        mod_p_quotient=q,
    )


# ---------------------------------------------------------------------------
# Independent pure-Python verifier
# ---------------------------------------------------------------------------


def verify_nullstellensatz_independent(cert: NullstellensatzCert | IdealMembershipCert) -> dict[str, Any]:
    """Recompute the polynomial identity from scratch in pure Python ``int`` arithmetic."""
    if len(cert.cofactors) != len(cert.generators):
        return {"valid": False, "error": "cofactor/generator length mismatch"}
    lhs = poly_lincomb(cert.cofactors, cert.generators)
    if cert.prime == 0:
        if cert.scale_c <= 0:
            return {"valid": False, "error": f"scale_c must be > 0, got {cert.scale_c}"}
        tgt = cert.target if isinstance(cert, IdealMembershipCert) else {(): 1}
        rhs = poly_scale(tgt, cert.scale_c)
        diff = poly_sub(lhs, rhs)
        ok = poly_is_zero(diff)
        return {
            "valid": ok,
            "mode": "ideal_membership" if isinstance(cert, IdealMembershipCert) else "nullstellensatz_z",
            "degree": cert.degree,
            "scale_c": cert.scale_c,
            "residual_terms": len(diff),
        }
    if cert.prime < 2 or not _is_prime_int(cert.prime):
        return {"valid": False, "error": f"invalid prime {cert.prime}"}
    lhs_mod = poly_add(lhs, poly_scale(cert.mod_p_quotient, cert.prime))
    tgt = cert.target if isinstance(cert, IdealMembershipCert) else {(): 1}
    diff = poly_sub(lhs_mod, tgt)
    ok = poly_is_zero(diff)
    return {
        "valid": ok,
        "mode": "ideal_membership_mod_p" if isinstance(cert, IdealMembershipCert) else "nullstellensatz_mod_p",
        "degree": cert.degree,
        "prime": cert.prime,
        "residual_terms": len(diff),
    }


# ---------------------------------------------------------------------------
# Standalone zero-axiom Lean 4.36.0 emitter (prelude + Init.Core only)
# ---------------------------------------------------------------------------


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


def _zint_explicit(n: int) -> str:
    if n == 0:
        return "ZInt.zero"
    if n > 0:
        return f"(ZInt.pos {_pos_explicit(n)})"
    return f"(ZInt.neg {_pos_explicit(-n)})"


def _lean_list(items: Sequence[str]) -> str:
    out = "List.nil"
    for item in reversed(items):
        out = f"(List.cons {item} {out})"
    return out


def _mon_to_lean(m: Monomial) -> str:
    return _lean_list([_pos_explicit(v) for v in sorted(m)])


def _poly_to_lean(p: PolyDict) -> str:
    """Encode a canonical ``PolyDict`` sorted in Lean's exact ``monCmp`` order."""
    from functools import cmp_to_key

    items = [(tuple(sorted(m)), c) for m, c in p.items() if c != 0]
    items.sort(key=cmp_to_key(lambda a, b: _mon_cmp(a[0], b[0])))
    term_strs = [f"(Prod.mk {_mon_to_lean(m)} {_zint_explicit(c)})" for m, c in items]
    return _lean_list(term_strs)


_STANDALONE_NULLSTELLENSATZ_CORE = r"""prelude
import Init.Core

namespace NilplieCert.Nullstellensatz

inductive Ord3 where
  | lt : Ord3
  | eq : Ord3
  | gt : Ord3

inductive Pos where
  | xH : Pos
  | xO : Pos → Pos
  | xI : Pos → Pos

def Pos.succ : Pos → Pos
  | .xH => .xO .xH
  | .xO p => .xI p
  | .xI p => .xO (Pos.succ p)

mutual
def Pos.add : Pos → Pos → Pos
  | .xH, q => Pos.succ q
  | .xO p, .xH => .xI p
  | .xO p, .xO q => .xO (Pos.add p q)
  | .xO p, .xI q => .xI (Pos.add p q)
  | .xI p, .xH => .xO (Pos.succ p)
  | .xI p, .xO q => .xI (Pos.add p q)
  | .xI p, .xI q => .xO (Pos.addCarry p q)

def Pos.addCarry : Pos → Pos → Pos
  | .xH, q => Pos.succ (Pos.succ q)
  | .xO p, .xH => .xO (Pos.succ p)
  | .xO p, .xO q => .xI (Pos.add p q)
  | .xO p, .xI q => .xO (Pos.addCarry p q)
  | .xI p, .xH => .xI (Pos.succ p)
  | .xI p, .xO q => .xO (Pos.addCarry p q)
  | .xI p, .xI q => .xI (Pos.addCarry p q)
end

def Pos.mul : Pos → Pos → Pos
  | .xH, q => q
  | .xO p, q => .xO (Pos.mul p q)
  | .xI p, q => Pos.add q (.xO (Pos.mul p q))

def Pos.cmpAux : Ord3 → Pos → Pos → Ord3
  | acc, .xH, .xH => acc
  | _, .xH, .xO _ => .lt
  | _, .xH, .xI _ => .lt
  | _, .xO _, .xH => .gt
  | _, .xI _, .xH => .gt
  | acc, .xO p, .xO q => Pos.cmpAux acc p q
  | _, .xO p, .xI q => Pos.cmpAux .lt p q
  | _, .xI p, .xO q => Pos.cmpAux .gt p q
  | acc, .xI p, .xI q => Pos.cmpAux acc p q

def Pos.cmp (a b : Pos) : Ord3 := Pos.cmpAux .eq a b

mutual
private theorem Pos.cmpAux_lt_ne : ∀ (p q : Pos), Pos.cmpAux .lt p q ≠ .eq
  | .xH, .xH, h => nomatch h
  | .xH, .xO _, h => nomatch h
  | .xH, .xI _, h => nomatch h
  | .xO _, .xH, h => nomatch h
  | .xI _, .xH, h => nomatch h
  | .xO p, .xO q, h => Pos.cmpAux_lt_ne p q h
  | .xO p, .xI q, h => Pos.cmpAux_lt_ne p q h
  | .xI p, .xO q, h => Pos.cmpAux_gt_ne p q h
  | .xI p, .xI q, h => Pos.cmpAux_lt_ne p q h

private theorem Pos.cmpAux_gt_ne : ∀ (p q : Pos), Pos.cmpAux .gt p q ≠ .eq
  | .xH, .xH, h => nomatch h
  | .xH, .xO _, h => nomatch h
  | .xH, .xI _, h => nomatch h
  | .xO _, .xH, h => nomatch h
  | .xI _, .xH, h => nomatch h
  | .xO p, .xO q, h => Pos.cmpAux_gt_ne p q h
  | .xO p, .xI q, h => Pos.cmpAux_lt_ne p q h
  | .xI p, .xO q, h => Pos.cmpAux_gt_ne p q h
  | .xI p, .xI q, h => Pos.cmpAux_gt_ne p q h
end

private theorem Pos.cmpAux_eq : ∀ (p q : Pos), Pos.cmpAux .eq p q = .eq → p = q
  | .xH, .xH, _ => rfl
  | .xH, .xO _, h => nomatch h
  | .xH, .xI _, h => nomatch h
  | .xO _, .xH, h => nomatch h
  | .xI _, .xH, h => nomatch h
  | .xO p, .xO q, h => congrArg Pos.xO (Pos.cmpAux_eq p q h)
  | .xO p, .xI q, h => False.elim (Pos.cmpAux_lt_ne p q h)
  | .xI p, .xO q, h => False.elim (Pos.cmpAux_gt_ne p q h)
  | .xI p, .xI q, h => congrArg Pos.xI (Pos.cmpAux_eq p q h)

theorem Pos.cmp_eq {a b : Pos} (h : Pos.cmp a b = .eq) : a = b :=
  Pos.cmpAux_eq a b h

def Pos.predDouble : Pos → Pos
  | .xH => .xH
  | .xO p => .xI (Pos.predDouble p)
  | .xI p => .xI (.xO p)

inductive ZInt where
  | zero : ZInt
  | pos : Pos → ZInt
  | neg : Pos → ZInt

def ZInt.zdouble : ZInt → ZInt
  | .zero => .zero
  | .pos p => .pos (.xO p)
  | .neg p => .neg (.xO p)

def ZInt.zdoubleSucc : ZInt → ZInt
  | .zero => .pos .xH
  | .pos p => .pos (.xI p)
  | .neg p => .neg (Pos.predDouble p)

def ZInt.zdoublePred : ZInt → ZInt
  | .zero => .neg .xH
  | .pos p => .pos (Pos.predDouble p)
  | .neg p => .neg (.xI p)

def ZInt.subPos : Pos → Pos → ZInt
  | .xH, .xH => .zero
  | .xH, .xO q => .neg (Pos.predDouble q)
  | .xH, .xI q => .neg (.xO q)
  | .xO p, .xH => .pos (Pos.predDouble p)
  | .xO p, .xO q => ZInt.zdouble (ZInt.subPos p q)
  | .xO p, .xI q => ZInt.zdoublePred (ZInt.subPos p q)
  | .xI p, .xH => .pos (.xO p)
  | .xI p, .xO q => ZInt.zdoubleSucc (ZInt.subPos p q)
  | .xI p, .xI q => ZInt.zdouble (ZInt.subPos p q)

def ZInt.add : ZInt → ZInt → ZInt
  | .zero, y => y
  | x, .zero => x
  | .pos p, .pos q => .pos (Pos.add p q)
  | .neg p, .neg q => .neg (Pos.add p q)
  | .pos p, .neg q => ZInt.subPos p q
  | .neg p, .pos q => ZInt.subPos q p

def ZInt.mul : ZInt → ZInt → ZInt
  | .zero, _ => .zero
  | _, .zero => .zero
  | .pos p, .pos q => .pos (Pos.mul p q)
  | .pos p, .neg q => .neg (Pos.mul p q)
  | .neg p, .pos q => .neg (Pos.mul p q)
  | .neg p, .neg q => .pos (Pos.mul p q)

def ZInt.isNonZero : ZInt → Bool
  | .zero => false
  | .pos _ => true
  | .neg _ => true

def ZInt.beq : ZInt → ZInt → Bool
  | .zero, .zero => true
  | .pos p, .pos q => match Pos.cmp p q with | .eq => true | _ => false
  | .neg p, .neg q => match Pos.cmp p q with | .eq => true | _ => false
  | _, _ => false

theorem ZInt.beq_eq_true : ∀ {a b : ZInt}, ZInt.beq a b = true → a = b
  | .zero, .zero, _ => rfl
  | .pos p, .pos q, h => by
    cases hc : Pos.cmp p q with
    | eq => exact congrArg ZInt.pos (Pos.cmp_eq hc)
    | lt =>
      have h0 : (match Pos.cmp p q with | .eq => true | _ => false) = true := h
      rw [hc] at h0; cases h0
    | gt =>
      have h0 : (match Pos.cmp p q with | .eq => true | _ => false) = true := h
      rw [hc] at h0; cases h0
  | .neg p, .neg q, h => by
    cases hc : Pos.cmp p q with
    | eq => exact congrArg ZInt.neg (Pos.cmp_eq hc)
    | lt =>
      have h0 : (match Pos.cmp p q with | .eq => true | _ => false) = true := h
      rw [hc] at h0; cases h0
    | gt =>
      have h0 : (match Pos.cmp p q with | .eq => true | _ => false) = true := h
      rw [hc] at h0; cases h0

structure CommRing (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

section RingLaws
variable {α : Type} (R : CommRing α)

theorem CR_add_zero (a : α) : R.add a R.zero = a :=
  Eq.trans (R.add_comm a R.zero) (R.zero_add a)

theorem CR_add_right_neg (a : α) : R.add a (R.neg a) = R.zero :=
  Eq.trans (R.add_comm a (R.neg a)) (R.add_left_neg a)

theorem CR_mul_one (a : α) : R.mul a R.one = a :=
  Eq.trans (R.mul_comm a R.one) (R.one_mul a)

theorem CR_right_distrib (a b c : α) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) :=
  Eq.trans (R.mul_comm (R.add a b) c)
    (Eq.trans (R.left_distrib c a b)
      (Eq.trans (congrArg (fun x => R.add x (R.mul c b)) (R.mul_comm c a))
        (congrArg (fun x => R.add (R.mul a c) x) (R.mul_comm c b))))

theorem CR_add_left_cancel {a b c : α} (h : R.add a b = R.add a c) : b = c := by
  have h1 : R.add (R.neg a) (R.add a b) = R.add (R.neg a) (R.add a c) :=
    congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

theorem CR_add_right_cancel {a b c : α} (h : R.add a c = R.add b c) : a = b :=
  CR_add_left_cancel R (Eq.trans (R.add_comm c a) (Eq.trans h (R.add_comm b c)))

theorem CR_mul_zero (a : α) : R.mul a R.zero = R.zero :=
  CR_add_left_cancel R (a := R.mul a R.zero)
    (Eq.trans (Eq.symm (R.left_distrib a R.zero R.zero))
      (Eq.trans (congrArg (R.mul a) (R.zero_add R.zero))
        (Eq.symm (CR_add_zero R (R.mul a R.zero)))))

theorem CR_zero_mul (a : α) : R.mul R.zero a = R.zero :=
  Eq.trans (R.mul_comm R.zero a) (CR_mul_zero R a)

theorem CR_neg_unique {a b : α} (h : R.add a b = R.zero) : a = R.neg b :=
  CR_add_right_cancel R (Eq.trans h (Eq.symm (R.add_left_neg b)))

theorem CR_neg_neg (a : α) : R.neg (R.neg a) = a :=
  Eq.symm (CR_neg_unique R (CR_add_right_neg R a))

theorem CR_neg_add (a b : α) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply Eq.symm; apply CR_neg_unique R
  rw [R.add_assoc, R.add_comm a b, ← R.add_assoc (R.neg b) b a, R.add_left_neg, R.zero_add,
      R.add_left_neg]

theorem CR_neg_mul_left (a b : α) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply CR_neg_unique R
  rw [← CR_right_distrib R (R.neg a) a b, R.add_left_neg, CR_zero_mul R]

theorem CR_neg_mul_right (a b : α) : R.mul a (R.neg b) = R.neg (R.mul a b) :=
  Eq.trans (R.mul_comm a (R.neg b))
    (Eq.trans (CR_neg_mul_left R b a) (congrArg R.neg (R.mul_comm b a)))

theorem CR_neg_mul_neg (a b : α) : R.mul (R.neg a) (R.neg b) = R.mul a b :=
  Eq.trans (CR_neg_mul_left R a (R.neg b))
    (Eq.trans (congrArg R.neg (CR_neg_mul_right R a b)) (CR_neg_neg R (R.mul a b)))

private theorem CR_add_swap (a b c d : α) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc a b (R.add c d), ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d,
      ← R.add_assoc a c (R.add b d)]

private theorem CR_double_add (a b : α) :
    R.add (R.add a b) (R.add a b) = R.add (R.add a a) (R.add b b) :=
  CR_add_swap R a b a b

private theorem CR_add_comm_left (a b c : α) :
    R.add a (R.add b c) = R.add b (R.add a c) := by
  rw [← R.add_assoc, R.add_comm a b, R.add_assoc]
end RingLaws

def evalPos {α : Type} (R : CommRing α) : Pos → α
  | .xH => R.one
  | .xO p => R.add (evalPos R p) (evalPos R p)
  | .xI p => R.add R.one (R.add (evalPos R p) (evalPos R p))

def evalZInt {α : Type} (R : CommRing α) : ZInt → α
  | .zero => R.zero
  | .pos p => evalPos R p
  | .neg p => R.neg (evalPos R p)

section EvalNum
variable {α : Type} (R : CommRing α)

theorem evalPos_succ : ∀ (p : Pos), evalPos R (Pos.succ p) = R.add R.one (evalPos R p)
  | .xH => rfl
  | .xO _ => rfl
  | .xI p => by
    change R.add (evalPos R (Pos.succ p)) (evalPos R (Pos.succ p)) =
      R.add R.one (R.add R.one (R.add (evalPos R p) (evalPos R p)))
    rw [evalPos_succ p, CR_double_add R, R.add_assoc]

mutual
theorem evalPos_add : ∀ (p q : Pos),
    evalPos R (Pos.add p q) = R.add (evalPos R p) (evalPos R q)
  | .xH, q => evalPos_succ R q
  | .xO p, .xH => R.add_comm R.one (evalPos R (.xO p))
  | .xO p, .xO q => by
    change R.add (evalPos R (Pos.add p q)) (evalPos R (Pos.add p q)) =
      R.add (R.add (evalPos R p) (evalPos R p)) (R.add (evalPos R q) (evalPos R q))
    rw [evalPos_add p q, CR_double_add R]
  | .xO p, .xI q => by
    change R.add R.one (R.add (evalPos R (Pos.add p q)) (evalPos R (Pos.add p q))) =
      R.add (R.add (evalPos R p) (evalPos R p)) (R.add R.one (R.add (evalPos R q) (evalPos R q)))
    rw [evalPos_add p q, CR_double_add R, CR_add_comm_left R]
  | .xI p, .xH => by
    change R.add (evalPos R (Pos.succ p)) (evalPos R (Pos.succ p)) =
      R.add (R.add R.one (R.add (evalPos R p) (evalPos R p))) R.one
    rw [evalPos_succ R p, CR_double_add R, R.add_assoc, R.add_comm R.one]
  | .xI p, .xO q => by
    change R.add R.one (R.add (evalPos R (Pos.add p q)) (evalPos R (Pos.add p q))) =
      R.add (R.add R.one (R.add (evalPos R p) (evalPos R p))) (R.add (evalPos R q) (evalPos R q))
    rw [evalPos_add p q, CR_double_add R, ← R.add_assoc]
  | .xI p, .xI q => by
    change R.add (evalPos R (Pos.addCarry p q)) (evalPos R (Pos.addCarry p q)) =
      R.add (R.add R.one (R.add (evalPos R p) (evalPos R p)))
            (R.add R.one (R.add (evalPos R q) (evalPos R q)))
    rw [evalPos_addCarry p q, CR_double_add R, CR_double_add R, CR_add_swap R]

theorem evalPos_addCarry : ∀ (p q : Pos),
    evalPos R (Pos.addCarry p q) = R.add R.one (R.add (evalPos R p) (evalPos R q))
  | .xH, q => by
    change evalPos R (Pos.succ (Pos.succ q)) = R.add R.one (R.add R.one (evalPos R q))
    rw [evalPos_succ R (Pos.succ q), evalPos_succ R q]
  | .xO p, .xH => by
    change R.add (evalPos R (Pos.succ p)) (evalPos R (Pos.succ p)) =
      R.add R.one (R.add (R.add (evalPos R p) (evalPos R p)) R.one)
    rw [evalPos_succ R p, CR_double_add R, R.add_assoc,
        R.add_comm R.one (R.add (evalPos R p) (evalPos R p))]
  | .xO p, .xO q => by
    change R.add R.one (R.add (evalPos R (Pos.add p q)) (evalPos R (Pos.add p q))) =
      R.add R.one (R.add (R.add (evalPos R p) (evalPos R p)) (R.add (evalPos R q) (evalPos R q)))
    rw [evalPos_add p q, CR_double_add R]
  | .xO p, .xI q => by
    change R.add (evalPos R (Pos.addCarry p q)) (evalPos R (Pos.addCarry p q)) =
      R.add R.one (R.add (R.add (evalPos R p) (evalPos R p))
                         (R.add R.one (R.add (evalPos R q) (evalPos R q))))
    rw [evalPos_addCarry p q, CR_double_add R, CR_double_add R, R.add_assoc,
        CR_add_comm_left R R.one (R.add (evalPos R p) (evalPos R p))]
  | .xI p, .xH => by
    change R.add R.one (R.add (evalPos R (Pos.succ p)) (evalPos R (Pos.succ p))) =
      R.add R.one (R.add (R.add R.one (R.add (evalPos R p) (evalPos R p))) R.one)
    rw [evalPos_succ R p, CR_double_add R, R.add_assoc R.one R.one,
        R.add_comm R.one (R.add R.one (R.add (evalPos R p) (evalPos R p)))]
  | .xI p, .xO q => by
    change R.add (evalPos R (Pos.addCarry p q)) (evalPos R (Pos.addCarry p q)) =
      R.add R.one (R.add (R.add R.one (R.add (evalPos R p) (evalPos R p)))
                         (R.add (evalPos R q) (evalPos R q)))
    rw [evalPos_addCarry p q, CR_double_add R, CR_double_add R, R.add_assoc,
        ← R.add_assoc R.one (R.add (evalPos R p) (evalPos R p))]
  | .xI p, .xI q => by
    change R.add R.one (R.add (evalPos R (Pos.addCarry p q)) (evalPos R (Pos.addCarry p q))) =
      R.add R.one (R.add (R.add R.one (R.add (evalPos R p) (evalPos R p)))
                         (R.add R.one (R.add (evalPos R q) (evalPos R q))))
    rw [evalPos_addCarry p q, CR_double_add R, CR_double_add R, CR_add_swap R]
end

theorem evalPos_mul : ∀ (p q : Pos),
    evalPos R (Pos.mul p q) = R.mul (evalPos R p) (evalPos R q)
  | .xH, q => Eq.symm (R.one_mul (evalPos R q))
  | .xO p, q => by
    change R.add (evalPos R (Pos.mul p q)) (evalPos R (Pos.mul p q)) =
      R.mul (R.add (evalPos R p) (evalPos R p)) (evalPos R q)
    rw [evalPos_mul p q, ← CR_right_distrib R]
  | .xI p, q => by
    change evalPos R (Pos.add q (.xO (Pos.mul p q))) =
      R.mul (R.add R.one (R.add (evalPos R p) (evalPos R p))) (evalPos R q)
    rw [evalPos_add R q (.xO (Pos.mul p q)), CR_right_distrib R, R.one_mul]
    change R.add (evalPos R q) (R.add (evalPos R (Pos.mul p q)) (evalPos R (Pos.mul p q))) =
      R.add (evalPos R q) (R.mul (R.add (evalPos R p) (evalPos R p)) (evalPos R q))
    rw [evalPos_mul p q, ← CR_right_distrib R]

theorem evalPos_predDouble : ∀ (p : Pos),
    R.add (evalPos R (Pos.predDouble p)) R.one = R.add (evalPos R p) (evalPos R p)
  | .xH => rfl
  | .xO p => by
    change R.add (R.add R.one (R.add (evalPos R (Pos.predDouble p)) (evalPos R (Pos.predDouble p)))) R.one =
      R.add (R.add (evalPos R p) (evalPos R p)) (R.add (evalPos R p) (evalPos R p))
    rw [← evalPos_predDouble p, R.add_comm R.one, R.add_assoc]
    exact Eq.symm (CR_double_add R (evalPos R (Pos.predDouble p)) R.one)
  | .xI p => by
    change R.add (R.add R.one (R.add (evalPos R (.xO p)) (evalPos R (.xO p)))) R.one =
      R.add (R.add R.one (evalPos R (.xO p))) (R.add R.one (evalPos R (.xO p)))
    rw [R.add_comm _ R.one, ← R.add_assoc, ← CR_double_add R]

theorem evalZInt_zdouble : ∀ (x : ZInt),
    evalZInt R (ZInt.zdouble x) = R.add (evalZInt R x) (evalZInt R x)
  | .zero => Eq.symm (R.zero_add R.zero)
  | .pos _ => rfl
  | .neg p => CR_neg_add R (evalPos R p) (evalPos R p)

theorem evalZInt_zdoubleSucc : ∀ (x : ZInt),
    evalZInt R (ZInt.zdoubleSucc x) = R.add R.one (R.add (evalZInt R x) (evalZInt R x))
  | .zero => by
    change R.one = R.add R.one (R.add R.zero R.zero)
    rw [R.zero_add, CR_add_zero R]
  | .pos _ => rfl
  | .neg p => by
    change R.neg (evalPos R (Pos.predDouble p)) =
      R.add R.one (R.add (R.neg (evalPos R p)) (R.neg (evalPos R p)))
    apply CR_add_left_cancel R (a := R.add (evalPos R p) (evalPos R p))
    rw [← evalPos_predDouble R p, R.add_comm (evalPos R (Pos.predDouble p)) R.one, R.add_assoc,
        CR_add_right_neg R, CR_add_zero R]
    rw [← CR_neg_add R, CR_add_comm_left R, R.add_comm R.one (evalPos R (Pos.predDouble p)),
        evalPos_predDouble R p, CR_add_right_neg R, CR_add_zero R]

theorem evalZInt_zdoublePred : ∀ (x : ZInt),
    evalZInt R (ZInt.zdoublePred x) = R.add (R.neg R.one) (R.add (evalZInt R x) (evalZInt R x))
  | .zero => by
    change R.neg R.one = R.add (R.neg R.one) (R.add R.zero R.zero)
    rw [R.zero_add, CR_add_zero R]
  | .pos p => by
    change evalPos R (Pos.predDouble p) = R.add (R.neg R.one) (R.add (evalPos R p) (evalPos R p))
    rw [← evalPos_predDouble R p, R.add_comm (evalPos R (Pos.predDouble p)) R.one,
        ← R.add_assoc, R.add_left_neg, R.zero_add]
  | .neg p => by
    change R.neg (R.add R.one (R.add (evalPos R p) (evalPos R p))) =
      R.add (R.neg R.one) (R.add (R.neg (evalPos R p)) (R.neg (evalPos R p)))
    rw [CR_neg_add R, CR_neg_add R]

theorem evalZInt_subPos : ∀ (p q : Pos),
    evalZInt R (ZInt.subPos p q) = R.add (evalPos R p) (R.neg (evalPos R q))
  | .xH, .xH => Eq.symm (CR_add_right_neg R R.one)
  | .xH, .xO q => by
    change R.neg (evalPos R (Pos.predDouble q)) =
      R.add R.one (R.neg (R.add (evalPos R q) (evalPos R q)))
    rw [← evalPos_predDouble R q, R.add_comm (evalPos R (Pos.predDouble q)) R.one,
        CR_neg_add R, ← R.add_assoc, CR_add_right_neg R, R.zero_add]
  | .xH, .xI q => by
    change R.neg (evalPos R (.xO q)) = R.add R.one (R.neg (R.add R.one (evalPos R (.xO q))))
    rw [CR_neg_add R, ← R.add_assoc, CR_add_right_neg R, R.zero_add]
  | .xO p, .xH => by
    change evalPos R (Pos.predDouble p) = R.add (evalPos R (.xO p)) (R.neg R.one)
    rw [show evalPos R (.xO p) = R.add (evalPos R p) (evalPos R p) from rfl,
        ← evalPos_predDouble R p, R.add_assoc, CR_add_right_neg R, CR_add_zero R]
  | .xO p, .xO q => by
    change evalZInt R (ZInt.zdouble (ZInt.subPos p q)) =
      R.add (R.add (evalPos R p) (evalPos R p)) (R.neg (R.add (evalPos R q) (evalPos R q)))
    rw [evalZInt_zdouble R, evalZInt_subPos p q, CR_double_add R, ← CR_neg_add R]
  | .xO p, .xI q => by
    change evalZInt R (ZInt.zdoublePred (ZInt.subPos p q)) =
      R.add (R.add (evalPos R p) (evalPos R p)) (R.neg (R.add R.one (R.add (evalPos R q) (evalPos R q))))
    rw [evalZInt_zdoublePred R, evalZInt_subPos p q, CR_double_add R, ← CR_neg_add R,
        CR_add_comm_left R (R.neg R.one), ← CR_neg_add R]
  | .xI p, .xH => by
    change evalPos R (.xO p) = R.add (R.add R.one (evalPos R (.xO p))) (R.neg R.one)
    rw [R.add_comm R.one (evalPos R (.xO p)), R.add_assoc, CR_add_right_neg R, CR_add_zero R]
  | .xI p, .xO q => by
    change evalZInt R (ZInt.zdoubleSucc (ZInt.subPos p q)) =
      R.add (R.add R.one (R.add (evalPos R p) (evalPos R p))) (R.neg (R.add (evalPos R q) (evalPos R q)))
    rw [evalZInt_zdoubleSucc R, evalZInt_subPos p q, CR_double_add R, ← CR_neg_add R,
        ← R.add_assoc]
  | .xI p, .xI q => by
    change evalZInt R (ZInt.zdouble (ZInt.subPos p q)) =
      R.add (R.add R.one (R.add (evalPos R p) (evalPos R p)))
            (R.neg (R.add R.one (R.add (evalPos R q) (evalPos R q))))
    rw [evalZInt_zdouble R, evalZInt_subPos p q,
        CR_neg_add R R.one (R.add (evalPos R q) (evalPos R q)),
        CR_add_swap R R.one (R.add (evalPos R p) (evalPos R p)) (R.neg R.one),
        CR_add_right_neg R, R.zero_add,
        CR_double_add R, ← CR_neg_add R]

theorem evalZInt_add : ∀ (x y : ZInt),
    evalZInt R (ZInt.add x y) = R.add (evalZInt R x) (evalZInt R y)
  | .zero, y => Eq.symm (R.zero_add (evalZInt R y))
  | .pos p, .zero => Eq.symm (CR_add_zero R (evalPos R p))
  | .neg p, .zero => Eq.symm (CR_add_zero R (R.neg (evalPos R p)))
  | .pos p, .pos q => evalPos_add R p q
  | .neg p, .neg q => Eq.trans (congrArg R.neg (evalPos_add R p q)) (CR_neg_add R _ _)
  | .pos p, .neg q => evalZInt_subPos R p q
  | .neg p, .pos q => Eq.trans (evalZInt_subPos R q p) (R.add_comm _ _)

theorem evalZInt_mul : ∀ (x y : ZInt),
    evalZInt R (ZInt.mul x y) = R.mul (evalZInt R x) (evalZInt R y)
  | .zero, y => Eq.symm (CR_zero_mul R (evalZInt R y))
  | .pos p, .zero => Eq.symm (CR_mul_zero R (evalPos R p))
  | .neg p, .zero => Eq.symm (CR_mul_zero R (R.neg (evalPos R p)))
  | .pos p, .pos q => evalPos_mul R p q
  | .pos p, .neg q =>
    Eq.trans (congrArg R.neg (evalPos_mul R p q)) (Eq.symm (CR_neg_mul_right R _ _))
  | .neg p, .pos q =>
    Eq.trans (congrArg R.neg (evalPos_mul R p q)) (Eq.symm (CR_neg_mul_left R _ _))
  | .neg p, .neg q =>
    Eq.trans (evalPos_mul R p q) (Eq.symm (CR_neg_mul_neg R _ _))
end EvalNum

abbrev Mon : Type := List Pos
abbrev Poly : Type := List (Mon × ZInt)

def monInsert (x : Pos) : Mon → Mon
  | List.nil => List.cons x List.nil
  | List.cons y ys =>
    match Pos.cmp x y with
    | .gt => List.cons y (monInsert x ys)
    | _ => List.cons x (List.cons y ys)

def monMul : Mon → Mon → Mon
  | List.nil, m2 => m2
  | List.cons x xs, m2 => monInsert x (monMul xs m2)

def monCmp : Mon → Mon → Ord3
  | List.nil, List.nil => .eq
  | List.nil, List.cons _ _ => .lt
  | List.cons _ _, List.nil => .gt
  | List.cons x xs, List.cons y ys =>
    match Pos.cmp x y with
    | .eq => monCmp xs ys
    | .lt => .lt
    | .gt => .gt

theorem monCmp_eq : ∀ {m1 m2 : Mon}, monCmp m1 m2 = .eq → m1 = m2
  | List.nil, List.nil, _ => rfl
  | List.nil, List.cons _ _, h => nomatch h
  | List.cons _ _, List.nil, h => nomatch h
  | List.cons x xs, List.cons y ys, h => by
    cases hc : Pos.cmp x y with
    | eq =>
      have hxs : monCmp xs ys = .eq := by
        have h0 : (match Pos.cmp x y with | .eq => monCmp xs ys | .lt => .lt | .gt => .gt) = .eq := h
        rw [hc] at h0; exact h0
      rw [Pos.cmp_eq hc, monCmp_eq hxs]
    | lt =>
      have h0 : (match Pos.cmp x y with | .eq => monCmp xs ys | .lt => .lt | .gt => .gt) = .eq := h
      rw [hc] at h0; cases h0
    | gt =>
      have h0 : (match Pos.cmp x y with | .eq => monCmp xs ys | .lt => .lt | .gt => .gt) = .eq := h
      rw [hc] at h0; cases h0

def polyInsertNZ (m : Mon) (c : ZInt) : Poly → Poly
  | List.nil => List.cons (Prod.mk m c) List.nil
  | List.cons (Prod.mk m' c') rest =>
    match monCmp m m' with
    | .lt => List.cons (Prod.mk m c) (List.cons (Prod.mk m' c') rest)
    | .gt => List.cons (Prod.mk m' c') (polyInsertNZ m c rest)
    | .eq =>
      match ZInt.isNonZero (ZInt.add c c') with
      | true => List.cons (Prod.mk m' (ZInt.add c c')) rest
      | false => rest

def polyInsert (m : Mon) (c : ZInt) (p : Poly) : Poly :=
  match ZInt.isNonZero c with
  | false => p
  | true => polyInsertNZ m c p

def polyAdd : Poly → Poly → Poly
  | List.nil, q => q
  | List.cons (Prod.mk m c) rest, q => polyInsert m c (polyAdd rest q)

def polyMulTerm (m : Mon) (c : ZInt) : Poly → Poly
  | List.nil => List.nil
  | List.cons (Prod.mk m' c') rest =>
    polyInsert (monMul m m') (ZInt.mul c c') (polyMulTerm m c rest)

def polyMul : Poly → Poly → Poly
  | List.nil, _ => List.nil
  | List.cons (Prod.mk m c) rest, q =>
    polyAdd (polyMulTerm m c q) (polyMul rest q)

def polyLinComb : List Poly → List Poly → Poly
  | List.cons h hs, List.cons f fs => polyAdd (polyMul h f) (polyLinComb hs fs)
  | _, _ => List.nil

def monBeq : Mon → Mon → Bool
  | List.nil, List.nil => true
  | List.cons x xs, List.cons y ys =>
    match Pos.cmp x y with
    | .eq => monBeq xs ys
    | _ => false
  | _, _ => false

theorem monBeq_eq_true : ∀ {m1 m2 : Mon}, monBeq m1 m2 = true → m1 = m2
  | List.nil, List.nil, _ => rfl
  | List.cons x xs, List.cons y ys, h => by
    cases hc : Pos.cmp x y with
    | eq =>
      have hxs : monBeq xs ys = true := by
        have h0 : (match Pos.cmp x y with | .eq => monBeq xs ys | _ => false) = true := h
        rw [hc] at h0; exact h0
      rw [Pos.cmp_eq hc, monBeq_eq_true hxs]
    | lt =>
      have h0 : (match Pos.cmp x y with | .eq => monBeq xs ys | _ => false) = true := h
      rw [hc] at h0; cases h0
    | gt =>
      have h0 : (match Pos.cmp x y with | .eq => monBeq xs ys | _ => false) = true := h
      rw [hc] at h0; cases h0

def polyBeq : Poly → Poly → Bool
  | List.nil, List.nil => true
  | List.cons (Prod.mk m1 c1) r1, List.cons (Prod.mk m2 c2) r2 =>
    match monBeq m1 m2 with
    | true =>
      match ZInt.beq c1 c2 with
      | true => polyBeq r1 r2
      | false => false
    | false => false
  | _, _ => false

theorem polyBeq_eq_true : ∀ {p q : Poly}, polyBeq p q = true → p = q
  | List.nil, List.nil, _ => rfl
  | List.cons (Prod.mk m1 c1) r1, List.cons (Prod.mk m2 c2) r2, h => by
    cases hm : monBeq m1 m2 with
    | false =>
      have h0 : (match monBeq m1 m2 with | true => _ | false => false) = true := h
      rw [hm] at h0; cases h0
    | true =>
      cases hc : ZInt.beq c1 c2 with
      | false =>
        have h0 :
            (match monBeq m1 m2 with
             | true => match ZInt.beq c1 c2 with | true => polyBeq r1 r2 | false => false
             | false => false) = true := h
        rw [hm, hc] at h0; cases h0
      | true =>
        have h0 :
            (match monBeq m1 m2 with
             | true => match ZInt.beq c1 c2 with | true => polyBeq r1 r2 | false => false
             | false => false) = true := h
        rw [hm, hc] at h0
        rw [monBeq_eq_true hm, ZInt.beq_eq_true hc, polyBeq_eq_true h0]

def evalMon {α : Type} (R : CommRing α) (ρ : Pos → α) : Mon → α
  | List.nil => R.one
  | List.cons x xs => R.mul (ρ x) (evalMon R ρ xs)

def evalPoly {α : Type} (R : CommRing α) (ρ : Pos → α) : Poly → α
  | List.nil => R.zero
  | List.cons (Prod.mk m c) rest => R.add (R.mul (evalZInt R c) (evalMon R ρ m)) (evalPoly R ρ rest)

inductive AllPolyZero {α : Type} (R : CommRing α) (ρ : Pos → α) : List Poly → Prop where
  | nil : AllPolyZero R ρ List.nil
  | cons : ∀ {f : Poly} {fs : List Poly},
      evalPoly R ρ f = R.zero → AllPolyZero R ρ fs → AllPolyZero R ρ (List.cons f fs)

section EvalPoly
variable {α : Type} (R : CommRing α) (ρ : Pos → α)

theorem evalMon_monInsert (x : Pos) : ∀ (m : Mon),
    evalMon R ρ (monInsert x m) = R.mul (ρ x) (evalMon R ρ m)
  | List.nil => rfl
  | List.cons y ys => by
    cases hc : Pos.cmp x y with
    | lt =>
      have hdef : monInsert x (List.cons y ys) = List.cons x (List.cons y ys) := by
        change (match Pos.cmp x y with | .gt => List.cons y (monInsert x ys) | _ => List.cons x (List.cons y ys)) = _
        rw [hc]
      rw [hdef]; rfl
    | eq =>
      have hdef : monInsert x (List.cons y ys) = List.cons x (List.cons y ys) := by
        change (match Pos.cmp x y with | .gt => List.cons y (monInsert x ys) | _ => List.cons x (List.cons y ys)) = _
        rw [hc]
      rw [hdef]; rfl
    | gt =>
      have hdef : monInsert x (List.cons y ys) = List.cons y (monInsert x ys) := by
        change (match Pos.cmp x y with | .gt => List.cons y (monInsert x ys) | _ => List.cons x (List.cons y ys)) = _
        rw [hc]
      rw [hdef]
      change R.mul (ρ y) (evalMon R ρ (monInsert x ys)) =
        R.mul (ρ x) (R.mul (ρ y) (evalMon R ρ ys))
      rw [evalMon_monInsert x ys, ← R.mul_assoc, R.mul_comm (ρ y) (ρ x), R.mul_assoc]

theorem evalMon_monMul : ∀ (m1 m2 : Mon),
    evalMon R ρ (monMul m1 m2) = R.mul (evalMon R ρ m1) (evalMon R ρ m2)
  | List.nil, m2 => Eq.symm (R.one_mul (evalMon R ρ m2))
  | List.cons x xs, m2 => by
    change evalMon R ρ (monInsert x (monMul xs m2)) =
      R.mul (R.mul (ρ x) (evalMon R ρ xs)) (evalMon R ρ m2)
    rw [evalMon_monInsert R ρ x (monMul xs m2), evalMon_monMul xs m2, ← R.mul_assoc]

private theorem isNonZero_false_eval : ∀ (c : ZInt), ZInt.isNonZero c = false → evalZInt R c = R.zero
  | .zero, _ => rfl
  | .pos _, h => nomatch h
  | .neg _, h => nomatch h

theorem evalPoly_polyInsertNZ (m : Mon) (c : ZInt) : ∀ (p : Poly),
    evalPoly R ρ (polyInsertNZ m c p) = R.add (R.mul (evalZInt R c) (evalMon R ρ m)) (evalPoly R ρ p)
  | List.nil => rfl
  | List.cons (Prod.mk m' c') rest => by
    cases hc : monCmp m m' with
    | lt =>
      have hdef : polyInsertNZ m c (List.cons (Prod.mk m' c') rest) =
          List.cons (Prod.mk m c) (List.cons (Prod.mk m' c') rest) := by
        change (match monCmp m m' with
          | .lt => List.cons (Prod.mk m c) (List.cons (Prod.mk m' c') rest)
          | .gt => List.cons (Prod.mk m' c') (polyInsertNZ m c rest)
          | .eq => match ZInt.isNonZero (ZInt.add c c') with
            | true => List.cons (Prod.mk m' (ZInt.add c c')) rest
            | false => rest) = _
        rw [hc]
      rw [hdef]; rfl
    | gt =>
      have hdef : polyInsertNZ m c (List.cons (Prod.mk m' c') rest) =
          List.cons (Prod.mk m' c') (polyInsertNZ m c rest) := by
        change (match monCmp m m' with
          | .lt => List.cons (Prod.mk m c) (List.cons (Prod.mk m' c') rest)
          | .gt => List.cons (Prod.mk m' c') (polyInsertNZ m c rest)
          | .eq => match ZInt.isNonZero (ZInt.add c c') with
            | true => List.cons (Prod.mk m' (ZInt.add c c')) rest
            | false => rest) = _
        rw [hc]
      rw [hdef]
      change R.add (R.mul (evalZInt R c') (evalMon R ρ m')) (evalPoly R ρ (polyInsertNZ m c rest)) =
        R.add (R.mul (evalZInt R c) (evalMon R ρ m))
              (R.add (R.mul (evalZInt R c') (evalMon R ρ m')) (evalPoly R ρ rest))
      rw [evalPoly_polyInsertNZ m c rest, CR_add_comm_left R]
    | eq =>
      have hm : m = m' := monCmp_eq hc
      cases hs : ZInt.isNonZero (ZInt.add c c') with
      | true =>
        have hdef : polyInsertNZ m c (List.cons (Prod.mk m' c') rest) =
            List.cons (Prod.mk m' (ZInt.add c c')) rest := by
          change (match monCmp m m' with
            | .lt => List.cons (Prod.mk m c) (List.cons (Prod.mk m' c') rest)
            | .gt => List.cons (Prod.mk m' c') (polyInsertNZ m c rest)
            | .eq => match ZInt.isNonZero (ZInt.add c c') with
              | true => List.cons (Prod.mk m' (ZInt.add c c')) rest
              | false => rest) = _
          rw [hc, hs]
        rw [hdef, hm]
        change R.add (R.mul (evalZInt R (ZInt.add c c')) (evalMon R ρ m')) (evalPoly R ρ rest) =
          R.add (R.mul (evalZInt R c) (evalMon R ρ m'))
                (R.add (R.mul (evalZInt R c') (evalMon R ρ m')) (evalPoly R ρ rest))
        rw [evalZInt_add R, CR_right_distrib R, R.add_assoc]
      | false =>
        have hdef : polyInsertNZ m c (List.cons (Prod.mk m' c') rest) = rest := by
          change (match monCmp m m' with
            | .lt => List.cons (Prod.mk m c) (List.cons (Prod.mk m' c') rest)
            | .gt => List.cons (Prod.mk m' c') (polyInsertNZ m c rest)
            | .eq => match ZInt.isNonZero (ZInt.add c c') with
              | true => List.cons (Prod.mk m' (ZInt.add c c')) rest
              | false => rest) = _
          rw [hc, hs]
        rw [hdef, hm]
        have hsz : R.add (evalZInt R c) (evalZInt R c') = R.zero := by
          rw [← evalZInt_add R]; exact isNonZero_false_eval R _ hs
        change evalPoly R ρ rest =
          R.add (R.mul (evalZInt R c) (evalMon R ρ m'))
                (R.add (R.mul (evalZInt R c') (evalMon R ρ m')) (evalPoly R ρ rest))
        rw [← R.add_assoc, ← CR_right_distrib R, hsz, CR_zero_mul R, R.zero_add]

theorem evalPoly_polyInsert (m : Mon) (c : ZInt) (p : Poly) :
    evalPoly R ρ (polyInsert m c p) = R.add (R.mul (evalZInt R c) (evalMon R ρ m)) (evalPoly R ρ p) := by
  cases hz : ZInt.isNonZero c with
  | false =>
    have hdef : polyInsert m c p = p := by unfold polyInsert; rw [hz]
    rw [hdef, isNonZero_false_eval R c hz, CR_zero_mul R, R.zero_add]
  | true =>
    have hdef : polyInsert m c p = polyInsertNZ m c p := by unfold polyInsert; rw [hz]
    rw [hdef, evalPoly_polyInsertNZ R ρ m c p]

theorem evalPoly_polyAdd : ∀ (p q : Poly),
    evalPoly R ρ (polyAdd p q) = R.add (evalPoly R ρ p) (evalPoly R ρ q)
  | List.nil, q => Eq.symm (R.zero_add (evalPoly R ρ q))
  | List.cons (Prod.mk m c) rest, q => by
    change evalPoly R ρ (polyInsert m c (polyAdd rest q)) =
      R.add (R.add (R.mul (evalZInt R c) (evalMon R ρ m)) (evalPoly R ρ rest)) (evalPoly R ρ q)
    rw [evalPoly_polyInsert R ρ, evalPoly_polyAdd rest q, ← R.add_assoc]

theorem evalPoly_polyMulTerm (m : Mon) (c : ZInt) : ∀ (q : Poly),
    evalPoly R ρ (polyMulTerm m c q) = R.mul (R.mul (evalZInt R c) (evalMon R ρ m)) (evalPoly R ρ q)
  | List.nil => Eq.symm (CR_mul_zero R _)
  | List.cons (Prod.mk m' c') rest => by
    change evalPoly R ρ (polyInsert (monMul m m') (ZInt.mul c c') (polyMulTerm m c rest)) =
      R.mul (R.mul (evalZInt R c) (evalMon R ρ m))
            (R.add (R.mul (evalZInt R c') (evalMon R ρ m')) (evalPoly R ρ rest))
    rw [evalPoly_polyInsert R ρ, evalZInt_mul R, evalMon_monMul R ρ,
        evalPoly_polyMulTerm m c rest, R.left_distrib]
    have hm4 :
        R.mul (R.mul (evalZInt R c) (evalZInt R c')) (R.mul (evalMon R ρ m) (evalMon R ρ m')) =
        R.mul (R.mul (evalZInt R c) (evalMon R ρ m)) (R.mul (evalZInt R c') (evalMon R ρ m')) := by
      rw [R.mul_assoc, R.mul_assoc, ← R.mul_assoc (evalZInt R c'),
          R.mul_comm (evalZInt R c') (evalMon R ρ m), R.mul_assoc (evalMon R ρ m)]
    rw [hm4]

theorem evalPoly_polyMul : ∀ (p q : Poly),
    evalPoly R ρ (polyMul p q) = R.mul (evalPoly R ρ p) (evalPoly R ρ q)
  | List.nil, q => Eq.symm (CR_zero_mul R (evalPoly R ρ q))
  | List.cons (Prod.mk m c) rest, q => by
    change evalPoly R ρ (polyAdd (polyMulTerm m c q) (polyMul rest q)) =
      R.mul (R.add (R.mul (evalZInt R c) (evalMon R ρ m)) (evalPoly R ρ rest)) (evalPoly R ρ q)
    rw [evalPoly_polyAdd R ρ, evalPoly_polyMulTerm R ρ, evalPoly_polyMul rest q,
        ← CR_right_distrib R]

theorem evalPoly_linComb_zero : ∀ (hs fs : List Poly),
    AllPolyZero R ρ fs → evalPoly R ρ (polyLinComb hs fs) = R.zero
  | List.nil, List.nil, _ => rfl
  | List.nil, List.cons _ _, _ => rfl
  | List.cons _ _, List.nil, _ => rfl
  | List.cons h hs, List.cons f fs, AllPolyZero.cons hf hfs => by
    change evalPoly R ρ (polyAdd (polyMul h f) (polyLinComb hs fs)) = R.zero
    rw [evalPoly_polyAdd R ρ, evalPoly_polyMul R ρ, hf, CR_mul_zero R,
        evalPoly_linComb_zero hs fs hfs, R.zero_add]

theorem nullstellensatz_z_sound
    (c : ZInt) (hs fs : List Poly)
    (hcheck : polyBeq (polyLinComb hs fs) (List.cons (Prod.mk List.nil c) List.nil) = true)
    (hc_ne : evalZInt R c ≠ R.zero) :
    AllPolyZero R ρ fs → False := by
  intro hzero
  have heq : polyLinComb hs fs = List.cons (Prod.mk List.nil c) List.nil := polyBeq_eq_true hcheck
  have h1 : evalPoly R ρ (polyLinComb hs fs) = R.zero := evalPoly_linComb_zero R ρ hs fs hzero
  rw [heq] at h1
  have h2 : evalZInt R c = R.zero := by
    change R.add (R.mul (evalZInt R c) R.one) R.zero = R.zero at h1
    rw [CR_mul_one R, CR_add_zero R] at h1
    exact h1
  exact hc_ne h2

theorem nullstellensatz_mod_p_sound
    (p : Pos) (hs fs : List Poly) (q : Poly)
    (hchar : evalPos R p = R.zero)
    (hone_ne : R.one ≠ R.zero)
    (hcheck :
      polyBeq
        (polyAdd (polyLinComb hs fs) (polyMul (List.cons (Prod.mk List.nil (.pos p)) List.nil) q))
        (List.cons (Prod.mk List.nil (.pos .xH)) List.nil) = true) :
    AllPolyZero R ρ fs → False := by
  intro hzero
  have heq := polyBeq_eq_true hcheck
  have hp0 : evalPoly R ρ (List.cons (Prod.mk List.nil (.pos p)) List.nil) = R.zero := by
    change R.add (R.mul (evalPos R p) R.one) R.zero = R.zero
    rw [hchar, CR_zero_mul R, R.zero_add]
  have hsum :
      evalPoly R ρ
        (polyAdd (polyLinComb hs fs) (polyMul (List.cons (Prod.mk List.nil (.pos p)) List.nil) q)) =
      R.zero := by
    rw [evalPoly_polyAdd R ρ, evalPoly_linComb_zero R ρ hs fs hzero, R.zero_add,
        evalPoly_polyMul R ρ, hp0, CR_zero_mul R]
  rw [heq] at hsum
  have h10 : R.one = R.zero := by
    change R.add (R.mul R.one R.one) R.zero = R.zero at hsum
    rw [R.one_mul, CR_add_zero R] at hsum
    exact hsum
  exact hone_ne h10

theorem ideal_membership_sound
    (c : ZInt) (g : Poly) (hs fs : List Poly)
    (hcheck : polyBeq (polyLinComb hs fs) (polyMul (List.cons (Prod.mk List.nil c) List.nil) g) = true) :
    AllPolyZero R ρ fs → R.mul (evalZInt R c) (evalPoly R ρ g) = R.zero := by
  intro hzero
  have heq := polyBeq_eq_true hcheck
  have h1 : evalPoly R ρ (polyLinComb hs fs) = R.zero := evalPoly_linComb_zero R ρ hs fs hzero
  rw [heq, evalPoly_polyMul R ρ] at h1
  change R.mul (R.add (R.mul (evalZInt R c) R.one) R.zero) (evalPoly R ρ g) = R.zero at h1
  rw [CR_mul_one R, CR_add_zero R] at h1
  exact h1

end EvalPoly

end NilplieCert.Nullstellensatz
"""


def emit_nullstellensatz_lean_cert(
    cert: NullstellensatzCert,
    *,
    module_name: str = "NullstellensatzCert",
    theorem_name: str = "system_inconsistent",
    standalone: bool = True,
) -> tuple[str, list[str]]:
    """Emit a zero-axiom (``[]``), 5/5-paranoid-kernel Lean 4.36.0 Nullstellensatz certificate."""
    indep = verify_nullstellensatz_independent(cert)
    if not indep["valid"]:
        raise ValueError(f"Refusing to emit invalid Nullstellensatz certificate: {indep}")

    header = _STANDALONE_NULLSTELLENSATZ_CORE if standalone else "import NilplieCert.Nullstellensatz\n"
    fs_lean = _lean_list([_poly_to_lean(f) for f in cert.generators])
    hs_lean = _lean_list([_poly_to_lean(h) for h in cert.cofactors])

    lines = [
        header,
        "set_option maxRecDepth 4096",
        "",
        f"namespace {module_name}",
        "open NilplieCert.Nullstellensatz",
        "",
        f"/- Macaulay degree = {cert.degree}, generators = {len(cert.generators)}, prime = {cert.prime}, scale_c = {cert.scale_c} -/",
        f"def fs : List Poly := {fs_lean}",
        f"def hs : List Poly := {hs_lean}",
        "",
    ]

    if cert.prime == 0:
        c_lean = _zint_explicit(cert.scale_c)
        lines += [
            f"def scaleC : ZInt := {c_lean}",
            "",
            f"theorem {theorem_name} {{α : Type}} (R : CommRing α) (ρ : Pos → α)",
            "    (hc_ne : evalZInt R scaleC ≠ R.zero) :",
            "    AllPolyZero R ρ fs → False :=",
            "  nullstellensatz_z_sound R ρ scaleC hs fs rfl hc_ne",
        ]
    else:
        p_lean = _pos_explicit(cert.prime)
        q_lean = _poly_to_lean(cert.mod_p_quotient)
        lines += [
            f"def charP : Pos := {p_lean}",
            f"def qPoly : Poly := {q_lean}",
            "",
            f"theorem {theorem_name} {{α : Type}} (R : CommRing α) (ρ : Pos → α)",
            "    (hchar : evalPos R charP = R.zero) (hone_ne : R.one ≠ R.zero) :",
            "    AllPolyZero R ρ fs → False :=",
            "  nullstellensatz_mod_p_sound R ρ charP hs fs qPoly hchar hone_ne rfl",
        ]

    lines += ["", f"end {module_name}", ""]
    return "\n".join(lines), [f"{module_name}.{theorem_name}"]


def emit_ideal_membership_lean_cert(
    cert: IdealMembershipCert,
    *,
    module_name: str = "IdealMembershipCert",
    theorem_name: str = "in_ideal",
    standalone: bool = True,
) -> tuple[str, list[str]]:
    """Emit a zero-axiom (``[]``), 5/5-paranoid-kernel Lean 4.36.0 scaled ideal membership certificate."""
    indep = verify_nullstellensatz_independent(cert)
    if not indep["valid"]:
        raise ValueError(f"Refusing to emit invalid ideal membership certificate: {indep}")

    if cert.prime != 0:
        raise NotImplementedError("Standalone Lean emission for ideal membership currently targets prime == 0.")

    header = _STANDALONE_NULLSTELLENSATZ_CORE if standalone else "import NilplieCert.Nullstellensatz\n"
    fs_lean = _lean_list([_poly_to_lean(f) for f in cert.generators])
    hs_lean = _lean_list([_poly_to_lean(h) for h in cert.cofactors])
    g_lean = _poly_to_lean(cert.target)
    c_lean = _zint_explicit(cert.scale_c)

    lines = [
        header,
        "set_option maxRecDepth 4096",
        "",
        f"namespace {module_name}",
        "open NilplieCert.Nullstellensatz",
        "",
        f"/- Macaulay degree = {cert.degree}, generators = {len(cert.generators)}, scale_c = {cert.scale_c} -/",
        f"def fs : List Poly := {fs_lean}",
        f"def hs : List Poly := {hs_lean}",
        f"def targetG : Poly := {g_lean}",
        f"def scaleC : ZInt := {c_lean}",
        "",
        f"theorem {theorem_name} {{α : Type}} (R : CommRing α) (ρ : Pos → α) :",
        "    AllPolyZero R ρ fs → R.mul (evalZInt R scaleC) (evalPoly R ρ targetG) = R.zero :=",
        "  ideal_membership_sound R ρ scaleC targetG hs fs rfl",
        "",
        f"end {module_name}",
        "",
    ]
    return "\n".join(lines), [f"{module_name}.{theorem_name}"]


# ---------------------------------------------------------------------------
# Built-in preset systems for CLI & smoke testing
# ---------------------------------------------------------------------------


def get_preset_system(name: str) -> dict[str, Any]:
    """Return a preset polynomial system dict for ``nilplie certify-poly --preset``."""
    presets: dict[str, dict[str, Any]] = {
        "circle_line_disjoint": {
            "vars": {"x": 1, "y": 2, "z": 3},
            "polys": [
                "x^2 + y^2 - 1",
                "x - 2",
                "x*y - z",
                "z^2 - 3*y + 1",
            ],
            "prime": 0,
            "target": None,
        },
        "mod3_only_inconsistent": {
            "vars": {"x": 1, "y": 2, "z": 3},
            "polys": [
                "3*x*y - 1",
                "x - y",
                "y^2 - z",
            ],
            "prime": 3,
            "target": None,
        },
        "mod2_only_inconsistent": {
            "vars": {"x": 1, "y": 2},
            "polys": [
                "2*x*y - 1",
                "x^2 - y",
            ],
            "prime": 2,
            "target": None,
        },
        "deformation_sq_obstruction": {
            "vars": {"x": 1, "y": 2, "z": 3},
            "polys": [
                "x - y",
                "x^2 + x*y + y^2 - z",
            ],
            "prime": 0,
            "target": "x^3 - y^3",
        },
    }
    if name not in presets:
        raise ValueError(f"Unknown preset {name!r}. Choose from: {sorted(presets)}")
    return presets[name]
