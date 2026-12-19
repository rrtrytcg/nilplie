import NilplieCert.Prelude

namespace NilplieCert.RefuteF23Char5H2
open NilplieCert

def d2_f23_M : SparseMat := (.node 18 [(45, 4)] (.node 9 [(12, 4), (39, 4)] (.node 4 [(1, 4), (7, 4), (19, 1), (29, 4)] (.node 2 [(5, 1), (17, 1), (21, 1), (27, 4)] (.node 1 [(16, 1), (26, 4)] (.node 0 [(15, 1), (25, 4)] .empty .empty) .empty) (.node 3 [(0, 4), (18, 1), (22, 1), (28, 4)] .empty .empty)) (.node 7 [(10, 1), (26, 1), (37, 4)] (.node 6 [(36, 4)] (.node 5 [(35, 4)] .empty .empty) .empty) (.node 8 [(27, 1), (38, 4)] .empty .empty))) (.node 14 [(17, 4), (44, 4)] (.node 12 [(15, 1), (31, 1), (42, 4)] (.node 11 [(41, 4)] (.node 10 [(40, 4)] .empty .empty) .empty) (.node 13 [(32, 1), (43, 4)] .empty .empty)) (.node 16 [(10, 1), (37, 1)] (.node 15 [(36, 1)] .empty .empty) (.node 17 [(11, 1)] .empty .empty)))) (.node 28 [(25, 1), (48, 1)] (.node 23 [(46, 1)] (.node 21 [(15, 1), (42, 1), (48, 4)] (.node 20 [(41, 1), (47, 4)] (.node 19 [(46, 4)] .empty .empty) .empty) (.node 22 [(16, 1), (49, 4)] .empty .empty)) (.node 26 [(46, 1)] (.node 25 [(45, 1)] (.node 24 [(47, 1)] .empty .empty) .empty) (.node 27 [(35, 4), (47, 1)] .empty .empty))) (.node 33 [(45, 4)] (.node 31 [(30, 1)] (.node 30 [(40, 4)] (.node 29 [(26, 1), (37, 1), (49, 1)] .empty .empty) .empty) (.node 32 [(31, 1), (42, 1)] .empty .empty)) (.node 35 [(45, 4)] (.node 34 [(47, 1)] .empty .empty) (.node 36 [(46, 4)] .empty .empty)))))
def d2_f23_sub : SparseMat := (.node 12 [(12, 1)] (.node 6 [(6, 1), (9, 4)] (.node 3 [(3, 1), (10, 1), (17, 4)] (.node 1 [(1, 4)] (.node 0 [(0, 4)] .empty .empty) (.node 2 [(2, 1), (8, 1), (11, 4)] .empty .empty)) (.node 5 [(5, 4)] (.node 4 [(4, 1)] .empty .empty) .empty)) (.node 9 [(6, 1), (13, 1), (20, 4)] (.node 8 [(8, 4)] (.node 7 [(7, 1), (10, 4)] .empty .empty) .empty) (.node 11 [(11, 1)] (.node 10 [(3, 1), (17, 1)] .empty .empty) .empty))) (.node 18 [(18, 4)] (.node 15 [(15, 4), (23, 1)] (.node 14 [(14, 1)] (.node 13 [(6, 1), (20, 1)] .empty .empty) .empty) (.node 17 [(7, 1)] (.node 16 [(16, 4)] .empty .empty) .empty)) (.node 21 [(21, 4)] (.node 20 [(9, 1)] (.node 19 [(19, 1), (23, 4)] .empty .empty) .empty) (.node 23 [(19, 4)] (.node 22 [(22, 1)] .empty .empty) .empty))))
def d2_f23_subInv : SparseMat := (.node 12 [(12, 1)] (.node 6 [(6, 1), (20, 1)] (.node 3 [(3, 3), (7, 3), (10, 3), (17, 2)] (.node 1 [(1, 4)] (.node 0 [(0, 4)] .empty .empty) (.node 2 [(2, 1), (8, 1), (11, 1)] .empty .empty)) (.node 5 [(5, 4)] (.node 4 [(4, 1)] .empty .empty) .empty)) (.node 9 [(20, 1)] (.node 8 [(8, 4)] (.node 7 [(17, 1)] .empty .empty) .empty) (.node 11 [(11, 1)] (.node 10 [(7, 4), (17, 1)] .empty .empty) .empty))) (.node 18 [(18, 4)] (.node 15 [(15, 4), (19, 4), (23, 4)] (.node 14 [(14, 1)] (.node 13 [(6, 3), (9, 1), (13, 1), (20, 3)] .empty .empty) .empty) (.node 17 [(3, 2), (7, 2), (10, 3), (17, 3)] (.node 16 [(16, 4)] .empty .empty) .empty)) (.node 21 [(21, 4)] (.node 20 [(6, 4), (13, 1), (20, 4)] (.node 19 [(23, 4)] .empty .empty) .empty) (.node 23 [(19, 4), (23, 4)] (.node 22 [(22, 1)] .empty .empty) .empty))))
def d2_f23_K : SparseMat := (.node 6 [(10, 4), (30, 1)] (.node 3 [(6, 1), (15, 1)] (.node 1 [(18, 1), (25, 1)] (.node 0 [(11, 1), (20, 1), (24, 1)] .empty .empty) (.node 2 [(23, 4), (26, 1)] .empty .empty)) (.node 5 [(1, 4), (7, 3), (16, 2), (22, 1), (29, 1)] (.node 4 [(19, 1), (23, 1)] .empty .empty) .empty)) (.node 10 [(11, 1), (20, 1), (34, 1)] (.node 8 [(0, 3), (12, 4), (21, 3), (28, 3), (32, 1)] (.node 7 [(5, 1), (11, 4), (20, 4), (27, 4)] .empty .empty) (.node 9 [(18, 4), (33, 1)] .empty .empty)) (.node 12 [(23, 1), (36, 1)] (.node 11 [(18, 4), (35, 1)] .empty .empty) .empty)))
def d2_f23_Ksub : SparseMat := (.node 6 [(4, 4)] (.node 3 [(3, 1)] (.node 1 [(6, 1), (10, 1)] (.node 0 [(5, 1), (9, 1)] .empty .empty) (.node 2 [(8, 4), (11, 1)] .empty .empty)) (.node 5 [(1, 4)] (.node 4 [(7, 1), (8, 1)] .empty .empty) .empty)) (.node 10 [(5, 1)] (.node 8 [(0, 3)] (.node 7 [(2, 1), (5, 4)] .empty .empty) (.node 9 [(6, 4), (12, 1)] .empty .empty)) (.node 12 [(8, 1)] (.node 11 [(6, 4)] .empty .empty) .empty)))
def d2_f23_KsubInv : SparseMat := (.node 6 [(11, 4)] (.node 3 [(3, 1)] (.node 1 [(5, 4)] (.node 0 [(8, 2)] .empty .empty) (.node 2 [(7, 1), (10, 1)] .empty .empty)) (.node 5 [(10, 1)] (.node 4 [(6, 4)] .empty .empty) .empty)) (.node 10 [(1, 1), (11, 1)] (.node 8 [(12, 1)] (.node 7 [(4, 1), (12, 4)] .empty .empty) (.node 9 [(0, 1), (10, 4)] .empty .empty)) (.node 12 [(9, 1), (11, 4)] (.node 11 [(2, 1), (12, 1)] .empty .empty) .empty)))
theorem d2_f23_rank_cert : ModPRankCert 5 37 50 24 d2_f23_M d2_f23_sub d2_f23_subInv d2_f23_K d2_f23_Ksub d2_f23_KsubInv [3, 4, 2, 7, 17, 9, 0, 1, 14, 12, 16, 8, 31, 21, 13, 27, 6, 22, 10, 20, 28, 18, 23, 11] [0, 1, 5, 10, 11, 12, 15, 16, 17, 25, 26, 27, 30, 31, 32, 35, 36, 37, 40, 41, 42, 45, 46, 47] [0, 1, 5, 6, 10, 11, 18, 19, 23, 24, 25, 26, 33] where
  p_ge_two := by decide
  validM := by rfl
  pivRows_ok := ⟨by rfl, by rfl⟩
  pivCols_ok := ⟨by rfl, by rfl⟩
  subM_linked := by rfl
  validSubInv := by rfl
  lower_bound := by rfl
  validK := by rfl
  upper_annihilates := by rfl
  kerCols_ok := ⟨by rfl, by rfl⟩
  Ksub_linked := by rfl
  validKsubInv := by rfl
  upper_indep := by rfl

theorem refutation_nullity_ne_target : ModPNullityNeTargetCert 5 37 50 24 24 d2_f23_M d2_f23_sub d2_f23_subInv d2_f23_K d2_f23_Ksub d2_f23_KsubInv [3, 4, 2, 7, 17, 9, 0, 1, 14, 12, 16, 8, 31, 21, 13, 27, 6, 22, 10, 20, 28, 18, 23, 11] [0, 1, 5, 10, 11, 12, 15, 16, 17, 25, 26, 27, 30, 31, 32, 35, 36, 37, 40, 41, 42, 45, 46, 47] [0, 1, 5, 6, 10, 11, 18, 19, 23, 24, 25, 26, 33] where
  rankCert := d2_f23_rank_cert
  nullity_ne := by decide

end NilplieCert.RefuteF23Char5H2
