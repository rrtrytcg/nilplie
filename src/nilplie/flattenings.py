"""Mode-j flattening SNFs over Z (order 3 & order k+1) and slice-rank / invertibility-radical
invariants over F_p (backed by python-flint).
"""

from __future__ import annotations

import itertools
from collections.abc import Sequence

import flint

from nilplie.constructors import GraphLieModel, HypergraphLieModel
from nilplie.flint_linalg import rank_mod_p, snf_invariants_sparse
from nilplie.tensor import IntegralStructureTensor


def _dense_to_sparse_rows(mat: Sequence[Sequence[int]]) -> list[dict[int, int]]:
    return [{j: int(v) for j, v in enumerate(row) if int(v) != 0} for row in mat]

BALANCED_2V2_CUTS: tuple[tuple[tuple[int, int], tuple[int, int]], ...] = (
    ((1, 2), (3, 4)),
    ((1, 3), (2, 4)),
    ((1, 4), (2, 3)),
)


def all_flattening_snfs(
    tensor: IntegralStructureTensor,
    axis_indices: Sequence[Sequence[int]] | None = None,
) -> dict[int, list[int]]:
    """Compute exact integer SNF invariant factors for every 1-vs-(order-1) mode flattening j = 1..order."""
    out: dict[int, list[int]] = {}
    for mode in range(1, tensor.order + 1):
        mat = tensor.mode_flattening(mode, axis_indices=axis_indices)
        out[mode] = snf_invariants_sparse(_dense_to_sparse_rows(mat))
    return out


def balanced_2v2_flattening_snfs(
    tensor: IntegralStructureTensor,
    axis_indices: Sequence[Sequence[int]] | None = None,
) -> dict[tuple[tuple[int, int], tuple[int, int]], list[int]]:
    """Compute exact integer SNF invariant factors for all three balanced 2-vs-2 matricizations
    of an order-4 (arity-3) tensor: ({1,2}|{3,4}), ({1,3}|{2,4}), ({1,4}|{2,3}).
    """
    if tensor.order != 4:
        raise ValueError(f"Balanced 2-vs-2 flattenings require an order-4 tensor (got order={tensor.order}).")
    out: dict[tuple[tuple[int, int], tuple[int, int]], list[int]] = {}
    for row_modes, col_modes in BALANCED_2V2_CUTS:
        mat = tensor.matricization(row_modes, col_modes, axis_indices=axis_indices)
        out[(row_modes, col_modes)] = snf_invariants_sparse(_dense_to_sparse_rows(mat))
    return out


def all_bipartition_flattening_snfs(
    tensor: IntegralStructureTensor,
    axis_indices: Sequence[Sequence[int]] | None = None,
) -> dict[tuple[tuple[int, ...], tuple[int, ...]], list[int]]:
    """Compute exact integer SNF invariant factors across EVERY unordered non-empty mode bipartition
    of `tensor` (for order 3: all 3 cuts; for order 4: all 7 cuts = four 1-vs-3 + three 2-vs-2).
    """
    order = tensor.order
    modes = tuple(range(1, order + 1))
    out: dict[tuple[tuple[int, ...], tuple[int, ...]], list[int]] = {}
    seen: set[frozenset[tuple[int, ...]]] = set()
    for r_len in range(1, order // 2 + 1):
        for r_modes in itertools.combinations(modes, r_len):
            c_modes = tuple(m for m in modes if m not in r_modes)
            key_set = frozenset((r_modes, c_modes))
            if key_set in seen:
                continue
            seen.add(key_set)
            mat = tensor.matricization(r_modes, c_modes, axis_indices=axis_indices)
            out[(r_modes, c_modes)] = snf_invariants_sparse(_dense_to_sparse_rows(mat))
    return out


def graph_flattening_snfs(model: GraphLieModel) -> dict[int, list[int]]:
    """Mode-1, mode-2, mode-3 SNFs of the bracket tensor T_G in Z^{n x n x m}."""
    axes = [model.v_indices, model.v_indices, model.e_indices]
    return all_flattening_snfs(model.tensor, axis_indices=axes)


def hypergraph_flattening_snfs(hmodel: HypergraphLieModel) -> dict[int, list[int]]:
    """Mode-1..mode-(k+1) SNFs of the k-uniform hypergraph bracket tensor T_H in Z^{n^k x m}."""
    axes = [hmodel.v_indices] * hmodel.k + [hmodel.e_indices]
    return all_flattening_snfs(hmodel.tensor, axis_indices=axes)


def hypergraph_balanced_2v2_snfs(
    hmodel: HypergraphLieModel,
) -> dict[tuple[tuple[int, int], tuple[int, int]], list[int]]:
    """All three balanced 2-vs-2 flattening SNFs of a 3-uniform hypergraph tensor T_H in Z^{n x n x n x m}."""
    if hmodel.k != 3:
        raise ValueError(f"hypergraph_balanced_2v2_snfs requires k=3 (got k={hmodel.k}).")
    axes = [hmodel.v_indices, hmodel.v_indices, hmodel.v_indices, hmodel.e_indices]
    return balanced_2v2_flattening_snfs(hmodel.tensor, axis_indices=axes)


def slice_rank_profile_mod_p(
    slices: Sequence[Sequence[Sequence[int]]],
    p: int,
) -> dict[int, int]:
    """Exact rank histogram over ALL p^m F_p-linear combinations of m integer n x n slice matrices.

    Uses fast bitmask Gray-code elimination for p = 2 and exact flint.nmod_mat for odd primes p.
    """
    m = len(slices)
    if m == 0:
        return {0: 1}
    n = len(slices[0])
    if n == 0:
        return {0: p**m}

    if p == 2:
        # Fast exact GF(2) Gray-code traversal
        s_masks: list[list[int]] = []
        for S in slices:
            rm: list[int] = []
            for i in range(n):
                mask = 0
                for j in range(n):
                    if int(S[i][j]) & 1:
                        mask |= 1 << j
                rm.append(mask)
            s_masks.append(rm)

        cur = [0] * n
        counts: dict[int, int] = {0: 1}
        prev_g = 0
        for step in range(1, 1 << m):
            g = step ^ (step >> 1)
            bit = (g ^ prev_g).bit_length() - 1
            sm = s_masks[bit]
            for i in range(n):
                cur[i] ^= sm[i]
            basis: dict[int, int] = {}
            for x in cur:
                v = x
                while v:
                    lead = v.bit_length() - 1
                    if lead in basis:
                        v ^= basis[lead]
                    else:
                        basis[lead] = v
                        break
            r = len(basis)
            counts[r] = counts.get(r, 0) + 1
            prev_g = g
        return dict(sorted(counts.items()))

    # General prime p: exact odometer traversal over F_p^m using flint.nmod_mat
    s_mod = [flint.nmod_mat([[int(x) % p for x in row] for row in S], p) for S in slices]
    cur_mat = flint.nmod_mat(n, n, p)
    coeffs = [0] * m
    counts = {0: 1}
    total = p**m
    for _ in range(1, total):
        pos = 0
        while True:
            coeffs[pos] += 1
            cur_mat = cur_mat + s_mod[pos]
            if coeffs[pos] < p:
                break
            coeffs[pos] = 0
            pos += 1
        r = rank_mod_p(cur_mat, p)
        counts[r] = counts.get(r, 0) + 1
    return dict(sorted(counts.items()))


def invertible_slice_count_mod_p(
    slices: Sequence[Sequence[Sequence[int]]],
    p: int,
) -> int:
    """Count invertible (full rank n) matrices in the F_p-span of `slices`."""
    if not slices:
        return 0
    n = len(slices[0])
    prof = slice_rank_profile_mod_p(slices, p)
    return prof.get(n, 0)


def invertibility_radical_dim_mod_p(
    slices: Sequence[Sequence[Sequence[int]]],
    p: int,
) -> int:
    """Compute exact dim_{F_p} N(S), Paper 4's invertibility radical of the slice space S = span(slices):
        N(S) = {A in S : for all B in S with det(B) != 0, det(A + B) != 0}
    (equals S if S contains no invertible matrix).
    Returns log_p(|N(S)|) after verifying N(S) is an exact F_p-subspace (when nonempty).
    """
    m = len(slices)
    if m == 0:
        return 0
    n = len(slices[0])
    s_mod = [flint.nmod_mat([[int(x) % p for x in row] for row in S], p) for S in slices]

    # Enumerate all elements of S (indexed by tuple in F_p^m) and find invertible set
    total = p**m
    all_mats: list[flint.nmod_mat] = []
    inv_indices: list[int] = []
    # Base-p indexing
    for idx in range(total):
        M = flint.nmod_mat(n, n, p)
        tmp = idx
        for k in range(m):
            c = tmp % p
            tmp //= p
            if c:
                M = M + flint.nmod_mat([[c * int(s_mod[k][i, j]) % p for j in range(n)] for i in range(n)], p)
        all_mats.append(M)
        if int(M.rank()) == n:
            inv_indices.append(idx)

    if not inv_indices:
        return m  # Every slice trivially preserves the empty invertible set

    # Fast lookup of invertibility by flattened mod-p tuple
    inv_set = set(inv_indices)
    # Addition in F_p^m by digitwise addition mod p
    def add_idx(a: int, b: int) -> int:
        res = 0
        mult = 1
        for _ in range(m):
            res += (((a % p) + (b % p)) % p) * mult
            a //= p
            b //= p
            mult *= p
        return res

    rad_count = 0
    for a in range(total):
        if all(add_idx(a, b) in inv_set for b in inv_indices):
            rad_count += 1
    # rad_count = p^dim
    dim = 0
    tmp = rad_count
    while tmp > 1:
        assert tmp % p == 0, f"Invertibility radical size {rad_count} not a power of {p}!"
        tmp //= p
        dim += 1
    return dim


def tensor_mode4_slice_rank_profile_mod_p(
    tensor: IntegralStructureTensor,
    v_indices: Sequence[int],
    e_indices: Sequence[int],
    p: int,
) -> dict[int, int]:
    """For any order-4 (arity-3) tensor restricted to V x V x V -> E, compute the exact
    mode-1 flattening rank profile of all p^m F_p-linear combinations of the m order-3 slices
    S_e in F_p^{n x n x n} (each flattened to an n x n^2 matrix over F_p).

    Uses fast bitmask Gray-code GF(2) elimination for p = 2 and flint.nmod_mat for odd primes p.
    """
    if tensor.arity != 3:
        raise ValueError(f"tensor_mode4_slice_rank_profile_mod_p expects arity=3 (got {tensor.arity}).")
    v_list = list(v_indices)
    e_list = list(e_indices)
    n, m = len(v_list), len(e_list)
    if m == 0:
        return {0: 1}
    if n == 0:
        return {0: p**m}
    v_pos = {v: i for i, v in enumerate(v_list)}
    e_pos = {e: k for k, e in enumerate(e_list)}

    if p == 2:
        s_masks = [[0] * n for _ in range(m)]
        for (i, j, l_idx, e_id), val in tensor.entries.items():
            if (int(val) & 1) == 0:
                continue
            ek = e_pos.get(e_id)
            if ek is None:
                continue
            vi, vj, vl = v_pos.get(i), v_pos.get(j), v_pos.get(l_idx)
            if vi is not None and vj is not None and vl is not None:
                s_masks[ek][vi] ^= 1 << (vj * n + vl)

        cur = [0] * n
        counts: dict[int, int] = {0: 1}
        prev_g = 0
        for step in range(1, 1 << m):
            g = step ^ (step >> 1)
            bit = (g ^ prev_g).bit_length() - 1
            sm = s_masks[bit]
            for i in range(n):
                cur[i] ^= sm[i]
            basis: dict[int, int] = {}
            for x in cur:
                v = x
                while v:
                    lead = v.bit_length() - 1
                    if lead in basis:
                        v ^= basis[lead]
                    else:
                        basis[lead] = v
                        break
            r = len(basis)
            counts[r] = counts.get(r, 0) + 1
            prev_g = g
        return dict(sorted(counts.items()))

    flat_slices = [flint.nmod_mat(n, n * n, p) for _ in range(m)]
    for (i, j, l_idx, e_id), val in tensor.entries.items():
        ek = e_pos.get(e_id)
        if ek is None:
            continue
        vi, vj, vl = v_pos.get(i), v_pos.get(j), v_pos.get(l_idx)
        if vi is not None and vj is not None and vl is not None:
            flat_slices[ek][vi, vj * n + vl] = (int(flat_slices[ek][vi, vj * n + vl]) + int(val)) % p

    cur_mat = flint.nmod_mat(n, n * n, p)
    coeffs = [0] * m
    counts = {0: 1}
    for _ in range(1, p**m):
        pos = 0
        while True:
            coeffs[pos] += 1
            cur_mat = cur_mat + flat_slices[pos]
            if coeffs[pos] < p:
                break
            coeffs[pos] = 0
            pos += 1
        r = rank_mod_p(cur_mat, p)
        counts[r] = counts.get(r, 0) + 1
    return dict(sorted(counts.items()))


def hypergraph_mode4_slice_rank_profile_mod_p(
    hmodel: HypergraphLieModel,
    p: int,
) -> dict[int, int]:
    """For a 3-uniform hypergraph H (order-4 tensor T_H in Z^{n x n x n x m}), compute the exact
    mode-1 flattening rank profile of all p^m F_p-linear combinations of the m order-3 slices.
    """
    if hmodel.k != 3:
        raise ValueError("hypergraph_mode4_slice_rank_profile_mod_p expects k=3.")
    return tensor_mode4_slice_rank_profile_mod_p(hmodel.tensor, hmodel.v_indices, hmodel.e_indices, p)
