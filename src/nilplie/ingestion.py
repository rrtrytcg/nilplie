"""Universal structure-constant ingestion for arbitrary Lie, Leibniz, Lie superalgebra,
and k-Lie algebras (GAP / LieAlgDB, Magma, JSON), plus classical non-2-step benchmarks.

All arithmetic is exact over Z (zero floating-point numbers).
"""

from __future__ import annotations

import json
import re
from collections.abc import Mapping
from dataclasses import dataclass, field
from typing import Any

from nilplie.tensor import IntegralStructureTensor


@dataclass(frozen=True)
class SuperStructureTensor:
    """Exact integral structure tensor of a Z_2-graded Lie superalgebra g = g_0 + g_1 over Z.

    `parities[i] in {0, 1}` gives the parity |e_i| of basis element e_i.
    """

    dim: int
    parities: tuple[int, ...]
    entries: Mapping[tuple[int, int, int], int] = field(default_factory=dict)
    basis_names: tuple[str, ...] | None = None
    name: str = ""

    def __post_init__(self) -> None:
        if len(self.parities) != self.dim:
            raise ValueError("parities length must equal dim.")
        if any(p not in (0, 1) for p in self.parities):
            raise ValueError("parities entries must be 0 (even) or 1 (odd).")
        clean: dict[tuple[int, int, int], int] = {}
        for key, val in self.entries.items():
            if len(key) != 3:
                raise ValueError(f"Expected 3-tuple key, got {key}.")
            i, j, k = int(key[0]), int(key[1]), int(key[2])
            if not (0 <= i < self.dim and 0 <= j < self.dim and 0 <= k < self.dim):
                raise ValueError(f"Index out of bounds in {key} for dim={self.dim}.")
            iv = int(val)
            if iv != 0:
                clean[(i, j, k)] = iv
        object.__setattr__(self, "entries", clean)

    def bracket_table(self) -> dict[tuple[int, int], dict[int, int]]:
        table: dict[tuple[int, int], dict[int, int]] = {}
        for (i, j, k), val in self.entries.items():
            table.setdefault((i, j), {})[k] = val
        return table

    def is_super_skew(self, p: int | None = None) -> bool:
        """Check Z_2-grading preservation and super-skew-symmetry [e_i, e_j] = -(-1)^{|i||j|} [e_j, e_i]."""
        for (i, j, k), val in self.entries.items():
            v = val % p if p is not None else val
            if v == 0:
                continue
            if (self.parities[i] + self.parities[j]) % 2 != self.parities[k]:
                return False
            sgn = -1 if (self.parities[i] & self.parities[j]) == 0 else 1
            opp = self.entries.get((j, i, k), 0)
            diff = opp - sgn * val
            if (diff % p if p is not None else diff) != 0:
                return False
        return True

    def check_super_jacobi(self, p: int | None = None) -> bool:
        """Verify the exact Z_2-graded super-Jacobi identity over Z (p=None) or F_p."""
        d = self.dim
        bt = self.bracket_table()
        par = self.parities
        for i in range(d):
            for j in range(d):
                for k in range(d):
                    acc: dict[int, int] = {}
                    for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
                        sgn = -1 if (par[a] & par[c]) == 1 else 1
                        for mid, c1 in bt.get((b, c), {}).items():
                            for out, c2 in bt.get((a, mid), {}).items():
                                acc[out] = acc.get(out, 0) + sgn * c1 * c2
                    for val in acc.values():
                        if (val % p if p is not None else val) != 0:
                            return False
        return True

    def to_structure_tensor(self) -> IntegralStructureTensor:
        """View underlying multilinear tensor as an `IntegralStructureTensor` (arity = 2)."""
        return IntegralStructureTensor(
            dim=self.dim,
            arity=2,
            entries=dict(self.entries),
            basis_names=self.basis_names,
            name=self.name,
        )


# =====================================================================
# Classical Non-2-Step Lie, Leibniz & Lie Superalgebra Benchmarks
# =====================================================================


def free_nilpotent_2_3() -> IntegralStructureTensor:
    """5-dimensional 3-step free nilpotent Lie algebra on 2 generators F_{2,3}:
    [e0, e1] = e2, [e0, e2] = e3, [e1, e2] = e4.
    """
    entries: dict[tuple[int, int, int], int] = {
        (0, 1, 2): 1,
        (1, 0, 2): -1,
        (0, 2, 3): 1,
        (2, 0, 3): -1,
        (1, 2, 4): 1,
        (2, 1, 4): -1,
    }
    return IntegralStructureTensor(
        dim=5,
        arity=2,
        entries=entries,
        grading=(1, 1, 2, 3, 3),
        basis_names=("x1", "x2", "y12", "z112", "z212"),
        name="F_2_3",
    )


def filiform_model(n: int) -> IntegralStructureTensor:
    """Standard n-dimensional model filiform Lie algebra L_n (n >= 3):
      [e_0, e_i] = e_{i+1}   (1 <= i <= n - 2).
    """
    if n < 3:
        raise ValueError(f"filiform_model L_n requires n >= 3 (got {n}).")
    entries: dict[tuple[int, int, int], int] = {}
    for i in range(1, n - 1):
        entries[(0, i, i + 1)] = 1
        entries[(i, 0, i + 1)] = -1
    return IntegralStructureTensor(
        dim=n,
        arity=2,
        entries=entries,
        basis_names=tuple(f"e{i}" for i in range(n)),
        name=f"L_{n}",
    )


def vergne_filiform(n: int) -> IntegralStructureTensor:
    """Even-dimensional model filiform Lie algebra Q_n (n >= 6 even):
      [e_0, e_i] = e_{i+1}                 (1 <= i <= n - 2)
      [e_i, e_{n-1-i}] = (-1)^{i-1} e_{n-1} (1 <= i < (n - 1) / 2)
    Classic benchmark with genuinely obstructed H^2_CE deformations ([c, c] != 0 in H^3_CE).
    """
    if n < 6 or n % 2 != 0:
        raise ValueError(f"vergne_filiform Q_n requires even n >= 6 (got {n}).")
    entries: dict[tuple[int, int, int], int] = {}
    for i in range(1, n - 1):
        entries[(0, i, i + 1)] = 1
        entries[(i, 0, i + 1)] = -1
    for i in range(1, n // 2):
        j = n - 1 - i
        if i < j:
            sgn = 1 if (i - 1) % 2 == 0 else -1
            entries[(i, j, n - 1)] = sgn
            entries[(j, i, n - 1)] = -sgn
    return IntegralStructureTensor(
        dim=n,
        arity=2,
        entries=entries,
        basis_names=tuple(f"e{i}" for i in range(n)),
        name=f"Q_{n}",
    )


def solvable_aff1() -> IntegralStructureTensor:
    """2-dimensional non-abelian solvable Lie algebra aff(1): [e0, e1] = e1 (rigid, H^2_CE = 0)."""
    return IntegralStructureTensor(
        dim=2,
        arity=2,
        entries={(0, 1, 1): 1, (1, 0, 1): -1},
        basis_names=("h", "x"),
        name="aff_1",
    )


def leibniz_cyclic_3() -> IntegralStructureTensor:
    """3-dimensional non-Lie right Leibniz algebra: [e0, e0] = e1, [e1, e0] = e2."""
    return IntegralStructureTensor(
        dim=3,
        arity=2,
        entries={(0, 0, 1): 1, (1, 0, 2): 1},
        basis_names=("e0", "e1", "e2"),
        name="Leib_3",
    )


def check_right_leibniz(tensor: IntegralStructureTensor, p: int | None = None) -> bool:
    """Verify the exact right Leibniz identity [[x, y], z] = [[x, z], y] + [x, [y, z]] over Z or F_p."""
    if tensor.arity != 2:
        raise ValueError("Leibniz identity requires arity=2.")
    d = tensor.dim
    bt = tensor.bracket_table()
    for x in range(d):
        for y in range(d):
            for z in range(d):
                acc: dict[int, int] = {}
                for mid, c1 in bt.get((x, y), {}).items():
                    for out, c2 in bt.get((mid, z), {}).items():
                        acc[out] = acc.get(out, 0) + c1 * c2
                for mid, c1 in bt.get((x, z), {}).items():
                    for out, c2 in bt.get((mid, y), {}).items():
                        acc[out] = acc.get(out, 0) - c1 * c2
                for mid, c1 in bt.get((y, z), {}).items():
                    for out, c2 in bt.get((x, mid), {}).items():
                        acc[out] = acc.get(out, 0) - c1 * c2
                for val in acc.values():
                    if (val % p if p is not None else val) != 0:
                        return False
    return True


def heisenberg_super(m: int, n_odd: int) -> SuperStructureTensor:
    """(2m + n_odd + 1)-dimensional nilpotent Heisenberg Lie superalgebra h_{m|n_odd}:
    even generators x_i, y_i (0 <= i < m), even center z, odd generators theta_a (0 <= a < n_odd),
    with [x_i, y_i] = z, [y_i, x_i] = -z, [theta_a, theta_a] = 2*z.
    """
    if m < 0 or n_odd < 0:
        raise ValueError("m and n_odd must be non-negative.")
    dim = 2 * m + n_odd + 1
    z = dim - 1
    parities = tuple([0] * (2 * m) + [1] * n_odd + [0])
    entries: dict[tuple[int, int, int], int] = {}
    for i in range(m):
        entries[(i, m + i, z)] = 1
        entries[(m + i, i, z)] = -1
    for a in range(n_odd):
        idx = 2 * m + a
        entries[(idx, idx, z)] = 2
    names = tuple(
        [f"x{i}" for i in range(m)]
        + [f"y{i}" for i in range(m)]
        + [f"theta{a}" for a in range(n_odd)]
        + ["z"]
    )
    return SuperStructureTensor(
        dim=dim,
        parities=parities,
        entries=entries,
        basis_names=names,
        name=f"h_{m}_{n_odd}",
    )


def osp_1_2() -> SuperStructureTensor:
    """5-dimensional simple Lie superalgebra osp(1|2) over Z:
    even basis (h=0, e=1, f=2), odd basis (u=3, v=4):
      [h, e] = 2e, [h, f] = -2f, [e, f] = h,
      [h, u] = u,  [h, v] = -v,  [e, v] = u, [f, u] = v,
      [u, u] = -2e, [v, v] = 2f, [u, v] = h.
    """
    entries: dict[tuple[int, int, int], int] = {
        # Even-even
        (0, 1, 1): 2,
        (1, 0, 1): -2,
        (0, 2, 2): -2,
        (2, 0, 2): 2,
        (1, 2, 0): 1,
        (2, 1, 0): -1,
        # Even-odd
        (0, 3, 3): 1,
        (3, 0, 3): -1,
        (0, 4, 4): -1,
        (4, 0, 4): 1,
        (1, 4, 3): 1,
        (4, 1, 3): -1,
        (2, 3, 4): 1,
        (3, 2, 4): -1,
        # Odd-odd (symmetric!)
        (3, 3, 1): -2,
        (4, 4, 2): 2,
        (3, 4, 0): 1,
        (4, 3, 0): 1,
    }
    return SuperStructureTensor(
        dim=5,
        parities=(0, 0, 0, 1, 1),
        entries=entries,
        basis_names=("h", "e", "f", "u", "v"),
        name="osp_1_2",
    )


# =====================================================================
# Native Readers: GAP / LieAlgDB, Magma, and Universal JSON
# =====================================================================


def _parse_int_expr(raw: str) -> int:
    """Parse an integer coefficient token such as `-2`, `(-1) * One(F)`, or `R!(-3)`."""
    s = raw.strip()
    s = re.sub(r"^[A-Za-z_][A-Za-z0-9_]*\s*!\s*", "", s)
    s = re.sub(r"\*\s*One\s*\([^)]*\)", "", s).strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    return int(s)


def _strip_gap_comments(text: str) -> str:
    return "\n".join(line.split("#", 1)[0] for line in text.splitlines())


def _parse_gap_nested_list(text: str) -> Any:
    """Parse a GAP nested bracketed integer list `[ [[1],[2]], ..., -1, 0 ]` safely without eval."""
    tokens = re.findall(r"\[|\]|,|-?[0-9]+", text)
    pos = 0

    def parse_val() -> Any:
        nonlocal pos
        if pos >= len(tokens):
            raise ValueError("Unexpected end of GAP list.")
        tok = tokens[pos]
        if tok == "[":
            pos += 1
            items: list[Any] = []
            while pos < len(tokens) and tokens[pos] != "]":
                items.append(parse_val())
                if pos < len(tokens) and tokens[pos] == ",":
                    pos += 1
            if pos >= len(tokens) or tokens[pos] != "]":
                raise ValueError("Unclosed '[' in GAP list.")
            pos += 1
            return items
        pos += 1
        return int(tok)

    return parse_val()


def from_gap_sc_table(text: str, *, name: str = "") -> IntegralStructureTensor:
    """Parse a GAP `.g` structure-constant table into an exact `IntegralStructureTensor`.

    Supports both:
      1. `EmptySCTable(d, zero, "antisymmetric"|"symmetric"|...)` + `SetEntrySCTable(T, i, j, [c1, k1, ...])`
      2. Raw GAP `LieAlgDB` structure-constant list `[ [ [[k...],[c...]], ... ], flag, zero ]`.
    """
    clean = _strip_gap_comments(text)
    m_empty = re.search(
        r"EmptySCTable\s*\(\s*([0-9]+)\s*,\s*[^,]+(?:,\s*\"([^\"]+)\")?\s*\)",
        clean,
    )
    if m_empty:
        d = int(m_empty.group(1))
        mode = (m_empty.group(2) or "").strip().lower()
        entries: dict[tuple[int, int, int], int] = {}
        for m_set in re.finditer(
            r"SetEntrySCTable\s*\(\s*[A-Za-z0-9_]+\s*,\s*([0-9]+)\s*,\s*([0-9]+)\s*,\s*\[([^\]]*)\]\s*\)",
            clean,
        ):
            i = int(m_set.group(1)) - 1
            j = int(m_set.group(2)) - 1
            raw_list = [tok.strip() for tok in m_set.group(3).split(",") if tok.strip()]
            if len(raw_list) % 2 != 0:
                raise ValueError(f"Odd-length SetEntrySCTable list: {m_set.group(3)!r}")
            for idx in range(0, len(raw_list), 2):
                c = _parse_int_expr(raw_list[idx])
                k = int(raw_list[idx + 1]) - 1
                if c != 0:
                    entries[(i, j, k)] = entries.get((i, j, k), 0) + c
                    if mode == "antisymmetric" and i != j:
                        entries[(j, i, k)] = entries.get((j, i, k), 0) - c
                    elif mode == "symmetric" and i != j:
                        entries[(j, i, k)] = entries.get((j, i, k), 0) + c
        return IntegralStructureTensor(dim=d, arity=2, entries=entries, name=name or f"gap_dim_{d}")

    # Otherwise parse raw GAP / LieAlgDB list format: [ row_1, ..., row_d, flag, zero ]
    start = clean.find("[")
    if start < 0:
        raise ValueError("Could not locate EmptySCTable or raw GAP SC table list.")
    parsed = _parse_gap_nested_list(clean[start:])
    if not isinstance(parsed, list) or len(parsed) < 2:
        raise ValueError("Invalid raw GAP SC table structure.")
    flag = parsed[-2] if isinstance(parsed[-2], int) else 0
    rows = parsed[:-2]
    d = len(rows)
    entries = {}
    for i, row in enumerate(rows):
        for j, cell in enumerate(row):
            if not (isinstance(cell, list) and len(cell) == 2):
                continue
            ks, cs = cell
            for k1, c in zip(ks, cs):
                k = int(k1) - 1
                if int(c) != 0:
                    entries[(i, j, k)] = entries.get((i, j, k), 0) + int(c)
    if flag == -1:
        # Ensure antisymmetry if only upper triangle was populated
        for (i, j, k), c in list(entries.items()):
            if i != j and (j, i, k) not in entries:
                entries[(j, i, k)] = -c
    return IntegralStructureTensor(dim=d, arity=2, entries=entries, name=name or f"gap_db_dim_{d}")


def from_magma_sc_table(
    text: str,
    *,
    name: str = "",
    antisymmetric: bool = True,
) -> IntegralStructureTensor:
    """Parse a Magma `.m` sparse `LieAlgebra<R, d | ...>` file into an exact `IntegralStructureTensor`.

    When `antisymmetric=True` (default, matching Magma's `LieAlgebra` constructor), any pair
    `(i, j, k)` with `i != j` whose opposite `(j, i, k)` is absent is auto-completed with `-c`.
    """
    clean = re.sub(r"//.*", "", text)
    m_dim = re.search(r"LieAlgebra\s*<\s*[^,]+,\s*([0-9]+)\s*\|", clean)
    if not m_dim:
        raise ValueError("Could not find `LieAlgebra<R, d | ...>` header in Magma source.")
    d = int(m_dim.group(1))
    entries: dict[tuple[int, int, int], int] = {}
    for m_tup in re.finditer(
        r"<\s*([0-9]+)\s*,\s*([0-9]+)\s*,\s*([0-9]+)\s*,\s*([^>]+)>",
        clean,
    ):
        i = int(m_tup.group(1)) - 1
        j = int(m_tup.group(2)) - 1
        k = int(m_tup.group(3)) - 1
        c = _parse_int_expr(m_tup.group(4))
        if c != 0:
            entries[(i, j, k)] = entries.get((i, j, k), 0) + c
    if antisymmetric:
        for (i, j, k), c in list(entries.items()):
            if i != j and (j, i, k) not in entries:
                entries[(j, i, k)] = -c
    return IntegralStructureTensor(dim=d, arity=2, entries=entries, name=name or f"magma_dim_{d}")


def from_json_sc_table(
    source: str | Mapping[str, Any],
) -> IntegralStructureTensor | SuperStructureTensor:
    """Parse a universal JSON structure-constant table for arbitrary Lie, Leibniz, Lie superalgebra,
    or k-Lie algebras.

    Schema:
      {
        "name": "...",
        "dim": d,
        "arity": 2,                  # optional, default 2
        "parities": [0, ..., 1],     # optional; if present returns SuperStructureTensor
        "basis_names": [...],        # optional
        "grading": [...],            # optional
        "antisymmetric": false,      # optional; if true & arity=2, auto-completes (j, i, k) = -c
        "entries": [[i1, ..., ik, out, coeff], ...]
      }
    """
    data = json.loads(source) if isinstance(source, str) else dict(source)
    d = int(data["dim"])
    arity = int(data.get("arity", 2))
    name = str(data.get("name", ""))
    bnames = tuple(str(x) for x in data["basis_names"]) if data.get("basis_names") else None
    antisym = bool(data.get("antisymmetric", False))

    if "parities" in data and data["parities"] is not None:
        if arity != 2:
            raise ValueError("SuperStructureTensor requires arity=2.")
        par = tuple(int(x) for x in data["parities"])
        s_entries: dict[tuple[int, int, int], int] = {}
        for item in data.get("entries", []):
            i, j, k, c = int(item[0]), int(item[1]), int(item[2]), int(item[3])
            if c != 0:
                s_entries[(i, j, k)] = s_entries.get((i, j, k), 0) + c
        return SuperStructureTensor(dim=d, parities=par, entries=s_entries, basis_names=bnames, name=name)

    entries: dict[tuple[int, ...], int] = {}
    for item in data.get("entries", []):
        if len(item) != arity + 2:
            raise ValueError(f"Expected entry of length {arity + 2}, got {item}.")
        key = tuple(int(x) for x in item[:-1])
        c = int(item[-1])
        if c != 0:
            entries[key] = entries.get(key, 0) + c
            if antisym and arity == 2 and key[0] != key[1]:
                rev = (key[1], key[0], key[2])
                if rev not in entries:
                    entries[rev] = -c
    grading = tuple(int(x) for x in data["grading"]) if data.get("grading") else None
    return IntegralStructureTensor(
        dim=d,
        arity=arity,
        entries=entries,
        grading=grading,
        basis_names=bnames,
        name=name,
    )
