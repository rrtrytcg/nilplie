# Exact Finite Checks Ledger for `nilplie`

## Result and reproduction

Run from the `nilplie/` directory with Python 3.11 or newer and assertions enabled:

~~~text
python -I -B -X utf8 scripts/replay_exact.py
~~~

The program [`replay_exact.py`](replay_exact.py) uses only the Python standard library (`collections`, `fractions`, `itertools`, `math`). It embeds its own witness entries, performs its own exact elimination over $\mathbb{F}_p$ and $\mathbb{Q}$, reads no files, spawns no subprocesses, uses no randomness, and contains zero floating-point arithmetic. It refuses optimized execution (`-O`) because every verification uses `assert`.

A successful run exits `0` and matches [`EXPECTED.txt`](EXPECTED.txt) byte-for-byte, ending with `PASS  all listed exact finite checks`.

## Fixed checks and scope boundary

| Routine | What is checked (finite exact witness) | What remains outside this replay |
|---|---|---|
| `_col_perm_det_control` | $3\times 3$ matrix mod $7$: `eliminate` agrees with full permutation-sum determinant (`5 mod 7`). | General correctness of arbitrary-size elimination. |
| `k2_qcent_ne_comm` | $K_2$ Dani–Mainkar Lie algebra ($\dim=3$): `dim_QCent` vs `dim_Comm` over $\mathbb{F}_2$ (`6` vs `4`), $\mathbb{F}_3$ (`4` vs `4`), and exact $\mathbb{Q}$-nullspaces (`4` vs `4`). | Full graph-family theorems over all $G$; Lean 4 kernel certificate `RefuteK2QCentNeComm.lean`. |
| `k3_h2_neg2_torsion` | $K_3$ (`Bw`) weight $-2$ adjoint $d^2_{-2}$ matrix ($30\times 36$, $63$ nonzeros): exact ranks $(30, 27, 30)$ mod $(2, 3, 5)$ and exact $\mathbb{Q}$-nullity $6$ verified vector-by-vector. | Full integral SNF elementary divisors `[3,3,3]` (verified by `python-flint` and `K3Char3Cert.lean`). |
| `sunflower5_2v2_slice` | `Sunflower5` (`0-1-2;0-3-4`) vs link-quad twist ($d=2$): all three balanced $2\mid 2$ flattenings have mod-$2$ rank $6$ for both tensors, while the mod-$2$ slice-rank profile separates them. | Full $2{,}177$-hypergraph OEIS A000665 census and `Sunflower5Cert.lean`. |
| `plucker_b4_k2_qder` | Plücker $B_4$ ($k=2$, $\dim=4$, $10$ entries): exact skew-symmetry & Jacobi identity over $\mathbb{Z}$, plus exact `Pure` (`13, 13, 13`) vs `QDer` (`12, 10, 10`) dimensions and $E_{0,0}$ separation mod $(2, 3, 5)$. | Arbitrary-$k$ parametric Plücker threshold theorem for all $B_{k+2}$. |
| `bivariate_sylvester` | Untruncated sparse $\mathbb{Z}[A, B]$ polynomial arithmetic and signed-permutation Sylvester determinant identities (`disc` and `256*disc^2`). | General deformation/obstruction classification over arbitrary rings. |

## Interpretation

These checks test transcription and standalone exact-arithmetic replay of finite witnesses without `python-flint`. Passing this ledger does **not** prove universal quantifiers, replace the `python-flint` census, or replace the zero-dependency Lean 4.36.0 proofs and multi-kernel replay.
