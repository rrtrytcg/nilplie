"""Exact integral structure tensors for binary Lie/Leibniz algebras (order 3)
and k-Lie / k-uniform hypergraph algebras (order k+1).
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field


@dataclass(frozen=True)
class IntegralStructureTensor:
    """Sparse exact integer structure tensor of an arity-k multilinear algebra over Z.

    For arity k = 2 (binary Lie/Leibniz algebra of dimension d):
        [e_i, e_j] = sum_m entries[(i, j, m)] * e_m   (order-3 tensor in Z^{d x d x d}).
    For arity k >= 3 (k-Lie / Filippov / k-uniform hypergraph algebra of dimension d):
        [e_{i_1}, ..., e_{i_k}] = sum_m entries[(i_1, ..., i_k, m)] * e_m   (order-(k+1) tensor).
    """

    dim: int
    arity: int = 2
    entries: Mapping[tuple[int, ...], int] = field(default_factory=dict)
    grading: tuple[int, ...] | None = None
    basis_names: tuple[str, ...] | None = None
    name: str = ""

    def __post_init__(self) -> None:
        if self.dim < 0:
            raise ValueError("Algebra dimension must be non-negative.")
        if self.arity < 2:
            raise ValueError("Arity k must be at least 2.")
        clean: dict[tuple[int, ...], int] = {}
        expected_len = self.arity + 1
        for key, val in self.entries.items():
            if len(key) != expected_len:
                raise ValueError(f"Tensor key {key} has length {len(key)}, expected {expected_len}.")
            if any(idx < 0 or idx >= self.dim for idx in key):
                raise ValueError(f"Tensor index out of bounds in {key} for dim={self.dim}.")
            iv = int(val)
            if iv != 0:
                clean[tuple(int(x) for x in key)] = iv
        object.__setattr__(self, "entries", clean)
        if self.grading is not None and len(self.grading) != self.dim:
            raise ValueError("Grading length must equal dim.")
        if self.basis_names is not None and len(self.basis_names) != self.dim:
            raise ValueError("basis_names length must equal dim.")

    @property
    def order(self) -> int:
        return self.arity + 1

    def bracket_basis(self, *indices: int) -> dict[int, int]:
        """Return sparse dict {out_idx: int_coeff} for [e_{i_1}, ..., e_{i_k}]."""
        if len(indices) != self.arity:
            raise ValueError(f"Expected {self.arity} input indices, got {len(indices)}.")
        prefix = tuple(indices)
        out: dict[int, int] = {}
        for key, val in self.entries.items():
            if key[:-1] == prefix:
                out[key[-1]] = val
        return out

    def bracket_table(self) -> dict[tuple[int, ...], dict[int, int]]:
        """Pre-index all nonzero brackets as {input_tuple: {out_idx: coeff}}."""
        table: dict[tuple[int, ...], dict[int, int]] = {}
        for key, val in self.entries.items():
            table.setdefault(key[:-1], {})[key[-1]] = val
        return table

    def is_alternating(self) -> bool:
        """Check whether the bracket vanishes on every tuple with a repeated basis index
        and changes sign under adjacent transpositions.
        """
        for key, val in self.entries.items():
            inp = key[:-1]
            out = key[-1]
            if len(set(inp)) < self.arity:
                return False
            for pos in range(self.arity - 1):
                swapped = list(inp)
                swapped[pos], swapped[pos + 1] = swapped[pos + 1], swapped[pos]
                if self.entries.get(tuple(swapped) + (out,), 0) != -val:
                    return False
        return True

    def check_jacobi(self, p: int | None = None) -> bool:
        """Verify the exact Jacobi identity for an arity-2 tensor over Z (`p=None`) or F_p."""
        if self.arity != 2:
            raise ValueError("check_jacobi requires arity=2.")
        d = self.dim
        bt = self.bracket_table()
        for i in range(d):
            for j in range(i + 1, d):
                for k in range(j + 1, d):
                    acc: dict[int, int] = {}
                    for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
                        for mid, c1 in bt.get((b, c), {}).items():
                            for out, c2 in bt.get((a, mid), {}).items():
                                acc[out] = acc.get(out, 0) + c1 * c2
                    for val in acc.values():
                        if (val % p if p is not None else val) != 0:
                            return False
        return True

    def mode_flattening(
        self,
        mode: int,
        axis_indices: Sequence[Sequence[int]] | None = None,
    ) -> list[list[int]]:
        """Compute the exact integer mode-j flattening matrix (1-indexed: mode in 1..arity+1).

        If axis_indices is provided, it must be a sequence of length (arity + 1) specifying
        the subset of basis indices along each axis (e.g. [V_indices, V_indices, E_indices]
        for the restricted 2-step nilpotent bracket tensor V x V -> E).
        """
        order = self.order
        if not (1 <= mode <= order):
            raise ValueError(f"Mode must be in 1..{order}, got {mode}.")
        if axis_indices is None:
            axes = [list(range(self.dim)) for _ in range(order)]
        else:
            if len(axis_indices) != order:
                raise ValueError(f"Expected {order} axis index lists, got {len(axis_indices)}.")
            axes = [list(ax) for ax in axis_indices]

        pos_maps = [{val: idx for idx, val in enumerate(ax)} for ax in axes]
        m0 = mode - 1
        nrows = len(axes[m0])
        other_axes = [i for i in range(order) if i != m0]
        other_sizes = [len(axes[i]) for i in other_axes]
        ncols = 1
        for sz in other_sizes:
            ncols *= sz
        if nrows == 0 or ncols == 0:
            return []

        # Strides for flattening other_axes in lexicographic order
        strides: list[int] = [1] * len(other_axes)
        acc = 1
        for pos in range(len(other_axes) - 1, -1, -1):
            strides[pos] = acc
            acc *= other_sizes[pos]

        mat = [[0] * ncols for _ in range(nrows)]
        for key, val in self.entries.items():
            # Check membership in restricted axes
            mapped = []
            ok = True
            for ax_i, idx_val in enumerate(key):
                mp = pos_maps[ax_i].get(idx_val)
                if mp is None:
                    ok = False
                    break
                mapped.append(mp)
            if not ok:
                continue
            r = mapped[m0]
            c = 0
            for pos, ax_i in enumerate(other_axes):
                c += mapped[ax_i] * strides[pos]
            mat[r][c] += val
        return mat

    def matricization(
        self,
        row_modes: Sequence[int],
        col_modes: Sequence[int],
        axis_indices: Sequence[Sequence[int]] | None = None,
    ) -> list[list[int]]:
        """Compute the exact integer matricization along an arbitrary bipartition
        (row_modes | col_modes) of the 1-indexed modes {1, ..., order}.

        For order-4 (k = 3) tensors, the three balanced 2-vs-2 cuts are:
            ((1, 2), (3, 4)), ((1, 3), (2, 4)), and ((1, 4), (2, 3)).
        """
        order = self.order
        r_m = [int(m) - 1 for m in row_modes]
        c_m = [int(m) - 1 for m in col_modes]
        if not r_m or not c_m:
            raise ValueError("Both row_modes and col_modes must be non-empty.")
        if len(r_m) + len(c_m) != order or set(r_m) | set(c_m) != set(range(order)):
            raise ValueError(
                f"(row_modes={tuple(row_modes)}, col_modes={tuple(col_modes)}) must partition 1..{order}."
            )

        if axis_indices is None:
            axes = [list(range(self.dim)) for _ in range(order)]
        else:
            if len(axis_indices) != order:
                raise ValueError(f"Expected {order} axis index lists, got {len(axis_indices)}.")
            axes = [list(ax) for ax in axis_indices]

        pos_maps = [{val: idx for idx, val in enumerate(ax)} for ax in axes]
        r_sizes = [len(axes[i]) for i in r_m]
        c_sizes = [len(axes[i]) for i in c_m]
        nrows = 1
        for sz in r_sizes:
            nrows *= sz
        ncols = 1
        for sz in c_sizes:
            ncols *= sz
        if nrows == 0 or ncols == 0:
            return []

        r_strides = [1] * len(r_m)
        acc = 1
        for pos in range(len(r_m) - 1, -1, -1):
            r_strides[pos] = acc
            acc *= r_sizes[pos]

        c_strides = [1] * len(c_m)
        acc = 1
        for pos in range(len(c_m) - 1, -1, -1):
            c_strides[pos] = acc
            acc *= c_sizes[pos]

        mat = [[0] * ncols for _ in range(nrows)]
        for key, val in self.entries.items():
            mapped: list[int] = []
            ok = True
            for ax_i, idx_val in enumerate(key):
                mp = pos_maps[ax_i].get(idx_val)
                if mp is None:
                    ok = False
                    break
                mapped.append(mp)
            if not ok:
                continue
            r = sum(mapped[ax_i] * r_strides[pos] for pos, ax_i in enumerate(r_m))
            c = sum(mapped[ax_i] * c_strides[pos] for pos, ax_i in enumerate(c_m))
            mat[r][c] += val
        return mat

    def slice_matrices(
        self,
        domain_indices: Sequence[int] | None = None,
        codomain_indices: Sequence[int] | None = None,
    ) -> list[list[list[int]]]:
        """For an arity-2 tensor, return the list of integer n x n mode-3 slice matrices S_e
        where (S_e)[i][j] = entries[(i, j, e)] for e in codomain_indices.
        """
        if self.arity != 2:
            raise ValueError("slice_matrices returns 2D slices for arity=2 tensors only.")
        dom = list(range(self.dim)) if domain_indices is None else list(domain_indices)
        cod = list(range(self.dim)) if codomain_indices is None else list(codomain_indices)
        dom_map = {v: i for i, v in enumerate(dom)}
        cod_map = {e: k for k, e in enumerate(cod)}
        n = len(dom)
        slices = [[[0] * n for _ in range(n)] for _ in range(len(cod))]
        for (i, j, e), val in self.entries.items():
            di, dj, ck = dom_map.get(i), dom_map.get(j), cod_map.get(e)
            if di is not None and dj is not None and ck is not None:
                slices[ck][di][dj] += val
        return slices
