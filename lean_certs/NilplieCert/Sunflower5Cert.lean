import NilplieCert.Prelude

namespace NilplieCert.Sunflower5Cert
open NilplieCert


def std_m1_M : SparseMat := (.node 2 [(2, 1), (10, (-1))] (.node 1 [(4, (-1)), (20, 1)] (.node 0 [(14, 1), (22, (-1)), (39, 1), (47, (-1))] .empty .empty) .empty) (.node 4 [(7, 1), (31, (-1))] (.node 3 [(9, (-1)), (41, 1)] .empty .empty) .empty))
def std_m1_R : SparseMat := (.node 25 [] (.node 12 [] (.node 6 [] (.node 3 [] (.node 1 [] (.node 0 [] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [] (.node 4 [] .empty .empty) .empty)) (.node 9 [] (.node 8 [] (.node 7 [] .empty .empty) .empty) (.node 11 [] (.node 10 [] .empty .empty) .empty))) (.node 19 [] (.node 16 [] (.node 14 [] (.node 13 [] .empty .empty) (.node 15 [] .empty .empty)) (.node 18 [] (.node 17 [] .empty .empty) .empty)) (.node 22 [] (.node 21 [] (.node 20 [(1, 1)] .empty .empty) .empty) (.node 24 [] (.node 23 [] .empty .empty) .empty)))) (.node 38 [] (.node 32 [] (.node 29 [] (.node 27 [] (.node 26 [] .empty .empty) (.node 28 [] .empty .empty)) (.node 31 [(4, (-1))] (.node 30 [] .empty .empty) .empty)) (.node 35 [] (.node 34 [] (.node 33 [] .empty .empty) .empty) (.node 37 [] (.node 36 [] .empty .empty) .empty))) (.node 44 [] (.node 41 [(3, 1)] (.node 40 [] (.node 39 [] .empty .empty) .empty) (.node 43 [] (.node 42 [] .empty .empty) .empty)) (.node 47 [(0, (-1))] (.node 46 [] (.node 45 [] .empty .empty) .empty) (.node 49 [] (.node 48 [] .empty .empty) .empty)))))
theorem std_m1_snf_trivial : TrivialSNFRightInvCert 5 50 std_m1_M std_m1_R where
  validM := by rfl
  validR := by rfl
  right_inv := by rfl

def std_m2_M : SparseMat := (.node 2 [(2, (-1)), (10, 1)] (.node 1 [(4, 1), (20, (-1))] (.node 0 [(14, (-1)), (22, 1), (39, (-1)), (47, 1)] .empty .empty) .empty) (.node 4 [(7, (-1)), (31, 1)] (.node 3 [(9, 1), (41, (-1))] .empty .empty) .empty))
def std_m2_R : SparseMat := (.node 25 [] (.node 12 [] (.node 6 [] (.node 3 [] (.node 1 [] (.node 0 [] .empty .empty) (.node 2 [(2, (-1))] .empty .empty)) (.node 5 [] (.node 4 [] .empty .empty) .empty)) (.node 9 [] (.node 8 [] (.node 7 [] .empty .empty) .empty) (.node 11 [] (.node 10 [] .empty .empty) .empty))) (.node 19 [] (.node 16 [] (.node 14 [] (.node 13 [] .empty .empty) (.node 15 [] .empty .empty)) (.node 18 [] (.node 17 [] .empty .empty) .empty)) (.node 22 [] (.node 21 [] (.node 20 [(1, (-1))] .empty .empty) .empty) (.node 24 [] (.node 23 [] .empty .empty) .empty)))) (.node 38 [] (.node 32 [] (.node 29 [] (.node 27 [] (.node 26 [] .empty .empty) (.node 28 [] .empty .empty)) (.node 31 [(4, 1)] (.node 30 [] .empty .empty) .empty)) (.node 35 [] (.node 34 [] (.node 33 [] .empty .empty) .empty) (.node 37 [] (.node 36 [] .empty .empty) .empty))) (.node 44 [] (.node 41 [(3, (-1))] (.node 40 [] (.node 39 [] .empty .empty) .empty) (.node 43 [] (.node 42 [] .empty .empty) .empty)) (.node 47 [(0, 1)] (.node 46 [] (.node 45 [] .empty .empty) .empty) (.node 49 [] (.node 48 [] .empty .empty) .empty)))))
theorem std_m2_snf_trivial : TrivialSNFRightInvCert 5 50 std_m2_M std_m2_R where
  validM := by rfl
  validR := by rfl
  right_inv := by rfl

def std_m3_M : SparseMat := (.node 2 [(2, 1), (10, (-1))] (.node 1 [(4, (-1)), (20, 1)] (.node 0 [(14, 1), (22, (-1)), (39, 1), (47, (-1))] .empty .empty) .empty) (.node 4 [(7, 1), (31, (-1))] (.node 3 [(9, (-1)), (41, 1)] .empty .empty) .empty))
def std_m3_R : SparseMat := (.node 25 [] (.node 12 [] (.node 6 [] (.node 3 [] (.node 1 [] (.node 0 [] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [] (.node 4 [] .empty .empty) .empty)) (.node 9 [] (.node 8 [] (.node 7 [] .empty .empty) .empty) (.node 11 [] (.node 10 [] .empty .empty) .empty))) (.node 19 [] (.node 16 [] (.node 14 [] (.node 13 [] .empty .empty) (.node 15 [] .empty .empty)) (.node 18 [] (.node 17 [] .empty .empty) .empty)) (.node 22 [] (.node 21 [] (.node 20 [(1, 1)] .empty .empty) .empty) (.node 24 [] (.node 23 [] .empty .empty) .empty)))) (.node 38 [] (.node 32 [] (.node 29 [] (.node 27 [] (.node 26 [] .empty .empty) (.node 28 [] .empty .empty)) (.node 31 [(4, (-1))] (.node 30 [] .empty .empty) .empty)) (.node 35 [] (.node 34 [] (.node 33 [] .empty .empty) .empty) (.node 37 [] (.node 36 [] .empty .empty) .empty))) (.node 44 [] (.node 41 [(3, 1)] (.node 40 [] (.node 39 [] .empty .empty) .empty) (.node 43 [] (.node 42 [] .empty .empty) .empty)) (.node 47 [(0, (-1))] (.node 46 [] (.node 45 [] .empty .empty) .empty) (.node 49 [] (.node 48 [] .empty .empty) .empty)))))
theorem std_m3_snf_trivial : TrivialSNFRightInvCert 5 50 std_m3_M std_m3_R where
  validM := by rfl
  validR := by rfl
  right_inv := by rfl

def std_m4_M : SparseMat := (.node 1 [(19, 1), (23, (-1)), (79, (-1)), (95, 1), (103, 1), (115, (-1))] (.node 0 [(7, 1), (11, (-1)), (27, (-1)), (35, 1), (51, 1), (55, (-1))] .empty .empty) .empty)
def std_m4_R : SparseMat := (.node 62 [] (.node 31 [] (.node 15 [] (.node 7 [] (.node 3 [] (.node 1 [] (.node 0 [] .empty .empty) (.node 2 [] .empty .empty)) (.node 5 [] (.node 4 [] .empty .empty) (.node 6 [] .empty .empty))) (.node 11 [] (.node 9 [] (.node 8 [] .empty .empty) (.node 10 [] .empty .empty)) (.node 13 [] (.node 12 [] .empty .empty) (.node 14 [] .empty .empty)))) (.node 23 [] (.node 19 [] (.node 17 [] (.node 16 [] .empty .empty) (.node 18 [] .empty .empty)) (.node 21 [] (.node 20 [] .empty .empty) (.node 22 [] .empty .empty))) (.node 27 [] (.node 25 [] (.node 24 [] .empty .empty) (.node 26 [] .empty .empty)) (.node 29 [] (.node 28 [] .empty .empty) (.node 30 [] .empty .empty))))) (.node 47 [] (.node 39 [] (.node 35 [] (.node 33 [] (.node 32 [] .empty .empty) (.node 34 [] .empty .empty)) (.node 37 [] (.node 36 [] .empty .empty) (.node 38 [] .empty .empty))) (.node 43 [] (.node 41 [] (.node 40 [] .empty .empty) (.node 42 [] .empty .empty)) (.node 45 [] (.node 44 [] .empty .empty) (.node 46 [] .empty .empty)))) (.node 55 [(0, (-1))] (.node 51 [] (.node 49 [] (.node 48 [] .empty .empty) (.node 50 [] .empty .empty)) (.node 53 [] (.node 52 [] .empty .empty) (.node 54 [] .empty .empty))) (.node 59 [] (.node 57 [] (.node 56 [] .empty .empty) (.node 58 [] .empty .empty)) (.node 61 [] (.node 60 [] .empty .empty) .empty))))) (.node 94 [] (.node 78 [] (.node 70 [] (.node 66 [] (.node 64 [] (.node 63 [] .empty .empty) (.node 65 [] .empty .empty)) (.node 68 [] (.node 67 [] .empty .empty) (.node 69 [] .empty .empty))) (.node 74 [] (.node 72 [] (.node 71 [] .empty .empty) (.node 73 [] .empty .empty)) (.node 76 [] (.node 75 [] .empty .empty) (.node 77 [] .empty .empty)))) (.node 86 [] (.node 82 [] (.node 80 [] (.node 79 [] .empty .empty) (.node 81 [] .empty .empty)) (.node 84 [] (.node 83 [] .empty .empty) (.node 85 [] .empty .empty))) (.node 90 [] (.node 88 [] (.node 87 [] .empty .empty) (.node 89 [] .empty .empty)) (.node 92 [] (.node 91 [] .empty .empty) (.node 93 [] .empty .empty))))) (.node 110 [] (.node 102 [] (.node 98 [] (.node 96 [] (.node 95 [] .empty .empty) (.node 97 [] .empty .empty)) (.node 100 [] (.node 99 [] .empty .empty) (.node 101 [] .empty .empty))) (.node 106 [] (.node 104 [] (.node 103 [] .empty .empty) (.node 105 [] .empty .empty)) (.node 108 [] (.node 107 [] .empty .empty) (.node 109 [] .empty .empty)))) (.node 118 [] (.node 114 [] (.node 112 [] (.node 111 [] .empty .empty) (.node 113 [] .empty .empty)) (.node 116 [] (.node 115 [(1, (-1))] .empty .empty) (.node 117 [] .empty .empty))) (.node 122 [] (.node 120 [] (.node 119 [] .empty .empty) (.node 121 [] .empty .empty)) (.node 124 [] (.node 123 [] .empty .empty) .empty))))))
theorem std_m4_snf_trivial : TrivialSNFRightInvCert 2 125 std_m4_M std_m4_R where
  validM := by rfl
  validR := by rfl
  right_inv := by rfl

def std_cut2v2_1_M : SparseMat := (.node 12 [] (.node 6 [] (.node 3 [(9, 1)] (.node 1 [(4, 1)] (.node 0 [] .empty .empty) (.node 2 [(2, (-1))] .empty .empty)) (.node 5 [(4, (-1))] (.node 4 [(7, (-1))] .empty .empty) .empty)) (.node 9 [] (.node 8 [] (.node 7 [(0, 1)] .empty .empty) .empty) (.node 11 [(0, (-1))] (.node 10 [(2, 1)] .empty .empty) .empty))) (.node 19 [(1, 1)] (.node 16 [] (.node 14 [] (.node 13 [] .empty .empty) (.node 15 [(9, (-1))] .empty .empty)) (.node 18 [] (.node 17 [] .empty .empty) .empty)) (.node 22 [] (.node 21 [] (.node 20 [(7, 1)] .empty .empty) .empty) (.node 24 [] (.node 23 [(1, (-1))] .empty .empty) .empty))))
def std_cut2v2_1_P : SparseMat := (.node 12 [] (.node 6 [] (.node 3 [(5, 1)] (.node 1 [(3, 1)] (.node 0 [] .empty .empty) (.node 2 [(2, (-1))] .empty .empty)) (.node 5 [(3, (-1))] (.node 4 [(4, (-1))] .empty .empty) .empty)) (.node 9 [] (.node 8 [] (.node 7 [(0, 1)] .empty .empty) .empty) (.node 11 [(0, (-1))] (.node 10 [(2, 1)] .empty .empty) .empty))) (.node 19 [(1, 1)] (.node 16 [] (.node 14 [] (.node 13 [] .empty .empty) (.node 15 [(5, (-1))] .empty .empty)) (.node 18 [] (.node 17 [] .empty .empty) .empty)) (.node 22 [] (.node 21 [] (.node 20 [(4, 1)] .empty .empty) .empty) (.node 24 [] (.node 23 [(1, (-1))] .empty .empty) .empty))))
def std_cut2v2_1_Lp : SparseMat := (.node 3 [(1, 1)] (.node 1 [(23, (-1))] (.node 0 [(11, (-1))] .empty .empty) (.node 2 [(2, (-1))] .empty .empty)) (.node 5 [(3, 1)] (.node 4 [(4, (-1))] .empty .empty) .empty))
def std_cut2v2_1_Q : SparseMat := (.node 3 [(4, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(9, 1)] (.node 4 [(7, 1)] .empty .empty) .empty))
def std_cut2v2_1_Rq : SparseMat := (.node 5 [] (.node 2 [(2, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty) (.node 4 [(3, 1)] (.node 3 [] .empty .empty) .empty)) (.node 8 [] (.node 7 [(4, 1)] (.node 6 [] .empty .empty) .empty) (.node 9 [(5, 1)] .empty .empty)))
theorem std_cut2v2_1_snf_trivial : TrivialSNFFactorizationCert 25 10 6 std_cut2v2_1_M std_cut2v2_1_P std_cut2v2_1_Lp std_cut2v2_1_Q std_cut2v2_1_Rq where
  validM := by rfl
  validP := by rfl
  validLp := by rfl
  validQ := by rfl
  validRq := by rfl
  factorization := by rfl
  left_inv_P := by rfl
  right_inv_Q := by rfl

def std_cut2v2_2_M : SparseMat := (.node 12 [] (.node 6 [] (.node 3 [(9, (-1))] (.node 1 [(4, (-1))] (.node 0 [] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(4, 1)] (.node 4 [(7, 1)] .empty .empty) .empty)) (.node 9 [] (.node 8 [] (.node 7 [(0, (-1))] .empty .empty) .empty) (.node 11 [(0, 1)] (.node 10 [(2, (-1))] .empty .empty) .empty))) (.node 19 [(1, (-1))] (.node 16 [] (.node 14 [] (.node 13 [] .empty .empty) (.node 15 [(9, 1)] .empty .empty)) (.node 18 [] (.node 17 [] .empty .empty) .empty)) (.node 22 [] (.node 21 [] (.node 20 [(7, (-1))] .empty .empty) .empty) (.node 24 [] (.node 23 [(1, 1)] .empty .empty) .empty))))
def std_cut2v2_2_P : SparseMat := (.node 12 [] (.node 6 [] (.node 3 [(5, (-1))] (.node 1 [(3, (-1))] (.node 0 [] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(3, 1)] (.node 4 [(4, 1)] .empty .empty) .empty)) (.node 9 [] (.node 8 [] (.node 7 [(0, (-1))] .empty .empty) .empty) (.node 11 [(0, 1)] (.node 10 [(2, (-1))] .empty .empty) .empty))) (.node 19 [(1, (-1))] (.node 16 [] (.node 14 [] (.node 13 [] .empty .empty) (.node 15 [(5, 1)] .empty .empty)) (.node 18 [] (.node 17 [] .empty .empty) .empty)) (.node 22 [] (.node 21 [] (.node 20 [(4, (-1))] .empty .empty) .empty) (.node 24 [] (.node 23 [(1, 1)] .empty .empty) .empty))))
def std_cut2v2_2_Lp : SparseMat := (.node 3 [(1, (-1))] (.node 1 [(23, 1)] (.node 0 [(11, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(3, (-1))] (.node 4 [(4, 1)] .empty .empty) .empty))
def std_cut2v2_2_Q : SparseMat := (.node 3 [(4, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(9, 1)] (.node 4 [(7, 1)] .empty .empty) .empty))
def std_cut2v2_2_Rq : SparseMat := (.node 5 [] (.node 2 [(2, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty) (.node 4 [(3, 1)] (.node 3 [] .empty .empty) .empty)) (.node 8 [] (.node 7 [(4, 1)] (.node 6 [] .empty .empty) .empty) (.node 9 [(5, 1)] .empty .empty)))
theorem std_cut2v2_2_snf_trivial : TrivialSNFFactorizationCert 25 10 6 std_cut2v2_2_M std_cut2v2_2_P std_cut2v2_2_Lp std_cut2v2_2_Q std_cut2v2_2_Rq where
  validM := by rfl
  validP := by rfl
  validLp := by rfl
  validQ := by rfl
  validRq := by rfl
  factorization := by rfl
  left_inv_P := by rfl
  right_inv_Q := by rfl

def std_cut2v2_3_M : SparseMat := (.node 5 [] (.node 2 [(2, (-1)), (10, 1)] (.node 1 [(19, 1), (23, (-1))] (.node 0 [(7, 1), (11, (-1))] .empty .empty) .empty) (.node 4 [(1, 1), (5, (-1))] (.node 3 [] .empty .empty) .empty)) (.node 8 [] (.node 7 [(4, (-1)), (20, 1)] (.node 6 [] .empty .empty) .empty) (.node 9 [(3, 1), (15, (-1))] .empty .empty)))
def std_cut2v2_3_P : SparseMat := (.node 5 [] (.node 2 [(1, (-1))] (.node 1 [(5, 1)] (.node 0 [(4, 1)] .empty .empty) .empty) (.node 4 [(0, 1)] (.node 3 [] .empty .empty) .empty)) (.node 8 [] (.node 7 [(3, (-1))] (.node 6 [] .empty .empty) .empty) (.node 9 [(2, 1)] .empty .empty)))
def std_cut2v2_3_Lp : SparseMat := (.node 3 [(7, (-1))] (.node 1 [(2, (-1))] (.node 0 [(4, 1)] .empty .empty) (.node 2 [(9, 1)] .empty .empty)) (.node 5 [(1, 1)] (.node 4 [(0, 1)] .empty .empty) .empty))
def std_cut2v2_3_Q : SparseMat := (.node 3 [(4, 1), (20, (-1))] (.node 1 [(2, 1), (10, (-1))] (.node 0 [(1, 1), (5, (-1))] .empty .empty) (.node 2 [(3, 1), (15, (-1))] .empty .empty)) (.node 5 [(19, 1), (23, (-1))] (.node 4 [(7, 1), (11, (-1))] .empty .empty) .empty))
def std_cut2v2_3_Rq : SparseMat := (.node 12 [] (.node 6 [] (.node 3 [] (.node 1 [] (.node 0 [] .empty .empty) (.node 2 [] .empty .empty)) (.node 5 [(0, (-1))] (.node 4 [] .empty .empty) .empty)) (.node 9 [] (.node 8 [] (.node 7 [] .empty .empty) .empty) (.node 11 [(4, (-1))] (.node 10 [(1, (-1))] .empty .empty) .empty))) (.node 19 [] (.node 16 [] (.node 14 [] (.node 13 [] .empty .empty) (.node 15 [(2, (-1))] .empty .empty)) (.node 18 [] (.node 17 [] .empty .empty) .empty)) (.node 22 [] (.node 21 [] (.node 20 [(3, (-1))] .empty .empty) .empty) (.node 24 [] (.node 23 [(5, (-1))] .empty .empty) .empty))))
theorem std_cut2v2_3_snf_trivial : TrivialSNFFactorizationCert 10 25 6 std_cut2v2_3_M std_cut2v2_3_P std_cut2v2_3_Lp std_cut2v2_3_Q std_cut2v2_3_Rq where
  validM := by rfl
  validP := by rfl
  validLp := by rfl
  validQ := by rfl
  validRq := by rfl
  factorization := by rfl
  left_inv_P := by rfl
  right_inv_Q := by rfl

def tw_m1_M : SparseMat := (.node 2 [(2, 1), (10, (-1))] (.node 1 [(4, (-1)), (7, (-1)), (20, 1), (31, 1)] (.node 0 [(14, 1), (17, 1), (22, (-1)), (33, (-1)), (38, 1), (39, (-2)), (46, (-1)), (47, 2)] .empty .empty) .empty) (.node 4 [(6, 1), (7, (-2)), (30, (-1)), (31, 2)] (.node 3 [(3, 1), (8, (-1)), (9, 2), (11, (-1)), (40, 1), (41, (-2))] .empty .empty) .empty))
def tw_m1_R : SparseMat := (.node 25 [] (.node 12 [] (.node 6 [(4, 1)] (.node 3 [(3, 1)] (.node 1 [] (.node 0 [] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [] (.node 4 [(1, (-1))] .empty .empty) .empty)) (.node 9 [] (.node 8 [] (.node 7 [] .empty .empty) .empty) (.node 11 [] (.node 10 [] .empty .empty) .empty))) (.node 19 [] (.node 16 [] (.node 14 [] (.node 13 [] .empty .empty) (.node 15 [] .empty .empty)) (.node 18 [] (.node 17 [] .empty .empty) .empty)) (.node 22 [] (.node 21 [] (.node 20 [] .empty .empty) .empty) (.node 24 [] (.node 23 [] .empty .empty) .empty)))) (.node 38 [] (.node 32 [] (.node 29 [] (.node 27 [] (.node 26 [] .empty .empty) (.node 28 [] .empty .empty)) (.node 31 [] (.node 30 [] .empty .empty) .empty)) (.node 35 [] (.node 34 [] (.node 33 [] .empty .empty) .empty) (.node 37 [] (.node 36 [] .empty .empty) .empty))) (.node 44 [] (.node 41 [] (.node 40 [] (.node 39 [] .empty .empty) .empty) (.node 43 [] (.node 42 [] .empty .empty) .empty)) (.node 47 [] (.node 46 [(0, (-1))] (.node 45 [] .empty .empty) .empty) (.node 49 [] (.node 48 [] .empty .empty) .empty)))))
theorem tw_m1_snf_trivial : TrivialSNFRightInvCert 5 50 tw_m1_M tw_m1_R where
  validM := by rfl
  validR := by rfl
  right_inv := by rfl

def tw_m2_M : SparseMat := (.node 2 [(2, (-1)), (10, 1)] (.node 1 [(4, 1), (7, 1), (20, (-1)), (31, (-1))] (.node 0 [(14, (-1)), (17, (-1)), (22, 1), (33, 1), (38, (-1)), (39, 2), (46, 1), (47, (-2))] .empty .empty) .empty) (.node 4 [(6, (-1)), (7, 2), (30, 1), (31, (-2))] (.node 3 [(3, (-1)), (8, 1), (9, (-2)), (11, 1), (40, (-1)), (41, 2)] .empty .empty) .empty))
def tw_m2_R : SparseMat := (.node 25 [] (.node 12 [] (.node 6 [(4, (-1))] (.node 3 [(3, (-1))] (.node 1 [] (.node 0 [] .empty .empty) (.node 2 [(2, (-1))] .empty .empty)) (.node 5 [] (.node 4 [(1, 1)] .empty .empty) .empty)) (.node 9 [] (.node 8 [] (.node 7 [] .empty .empty) .empty) (.node 11 [] (.node 10 [] .empty .empty) .empty))) (.node 19 [] (.node 16 [] (.node 14 [] (.node 13 [] .empty .empty) (.node 15 [] .empty .empty)) (.node 18 [] (.node 17 [] .empty .empty) .empty)) (.node 22 [] (.node 21 [] (.node 20 [] .empty .empty) .empty) (.node 24 [] (.node 23 [] .empty .empty) .empty)))) (.node 38 [] (.node 32 [] (.node 29 [] (.node 27 [] (.node 26 [] .empty .empty) (.node 28 [] .empty .empty)) (.node 31 [] (.node 30 [] .empty .empty) .empty)) (.node 35 [] (.node 34 [] (.node 33 [] .empty .empty) .empty) (.node 37 [] (.node 36 [] .empty .empty) .empty))) (.node 44 [] (.node 41 [] (.node 40 [] (.node 39 [] .empty .empty) .empty) (.node 43 [] (.node 42 [] .empty .empty) .empty)) (.node 47 [] (.node 46 [(0, 1)] (.node 45 [] .empty .empty) .empty) (.node 49 [] (.node 48 [] .empty .empty) .empty)))))
theorem tw_m2_snf_trivial : TrivialSNFRightInvCert 5 50 tw_m2_M tw_m2_R where
  validM := by rfl
  validR := by rfl
  right_inv := by rfl

def tw_m3_M : SparseMat := (.node 2 [(2, 1), (10, (-1))] (.node 1 [(4, (-1)), (7, (-1)), (20, 1), (31, 1)] (.node 0 [(14, 1), (17, 1), (22, (-1)), (33, (-1)), (38, 1), (39, (-2)), (46, (-1)), (47, 2)] .empty .empty) .empty) (.node 4 [(6, 1), (7, (-2)), (30, (-1)), (31, 2)] (.node 3 [(3, 1), (8, (-1)), (9, 2), (11, (-1)), (40, 1), (41, (-2))] .empty .empty) .empty))
def tw_m3_R : SparseMat := (.node 25 [] (.node 12 [] (.node 6 [(4, 1)] (.node 3 [(3, 1)] (.node 1 [] (.node 0 [] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [] (.node 4 [(1, (-1))] .empty .empty) .empty)) (.node 9 [] (.node 8 [] (.node 7 [] .empty .empty) .empty) (.node 11 [] (.node 10 [] .empty .empty) .empty))) (.node 19 [] (.node 16 [] (.node 14 [] (.node 13 [] .empty .empty) (.node 15 [] .empty .empty)) (.node 18 [] (.node 17 [] .empty .empty) .empty)) (.node 22 [] (.node 21 [] (.node 20 [] .empty .empty) .empty) (.node 24 [] (.node 23 [] .empty .empty) .empty)))) (.node 38 [] (.node 32 [] (.node 29 [] (.node 27 [] (.node 26 [] .empty .empty) (.node 28 [] .empty .empty)) (.node 31 [] (.node 30 [] .empty .empty) .empty)) (.node 35 [] (.node 34 [] (.node 33 [] .empty .empty) .empty) (.node 37 [] (.node 36 [] .empty .empty) .empty))) (.node 44 [] (.node 41 [] (.node 40 [] (.node 39 [] .empty .empty) .empty) (.node 43 [] (.node 42 [] .empty .empty) .empty)) (.node 47 [] (.node 46 [(0, (-1))] (.node 45 [] .empty .empty) .empty) (.node 49 [] (.node 48 [] .empty .empty) .empty)))))
theorem tw_m3_snf_trivial : TrivialSNFRightInvCert 5 50 tw_m3_M tw_m3_R where
  validM := by rfl
  validR := by rfl
  right_inv := by rfl

def tw_m4_M : SparseMat := (.node 1 [(8, 1), (16, (-1)), (19, (-2)), (23, 2), (28, (-1)), (40, 1), (76, 1), (79, 2), (80, (-1)), (95, (-2)), (103, (-2)), (115, 2)] (.node 0 [(7, 1), (11, (-1)), (19, 1), (23, (-1)), (27, (-1)), (35, 1), (51, 1), (55, (-1)), (79, (-1)), (95, 1), (103, 1), (115, (-1))] .empty .empty) .empty)
def tw_m4_R : SparseMat := (.node 62 [] (.node 31 [] (.node 15 [] (.node 7 [] (.node 3 [] (.node 1 [] (.node 0 [] .empty .empty) (.node 2 [] .empty .empty)) (.node 5 [] (.node 4 [] .empty .empty) (.node 6 [] .empty .empty))) (.node 11 [] (.node 9 [] (.node 8 [] .empty .empty) (.node 10 [] .empty .empty)) (.node 13 [] (.node 12 [] .empty .empty) (.node 14 [] .empty .empty)))) (.node 23 [] (.node 19 [] (.node 17 [] (.node 16 [] .empty .empty) (.node 18 [] .empty .empty)) (.node 21 [] (.node 20 [] .empty .empty) (.node 22 [] .empty .empty))) (.node 27 [] (.node 25 [] (.node 24 [] .empty .empty) (.node 26 [] .empty .empty)) (.node 29 [] (.node 28 [] .empty .empty) (.node 30 [] .empty .empty))))) (.node 47 [] (.node 39 [] (.node 35 [] (.node 33 [] (.node 32 [] .empty .empty) (.node 34 [] .empty .empty)) (.node 37 [] (.node 36 [] .empty .empty) (.node 38 [] .empty .empty))) (.node 43 [] (.node 41 [] (.node 40 [] .empty .empty) (.node 42 [] .empty .empty)) (.node 45 [] (.node 44 [] .empty .empty) (.node 46 [] .empty .empty)))) (.node 55 [] (.node 51 [] (.node 49 [] (.node 48 [] .empty .empty) (.node 50 [] .empty .empty)) (.node 53 [] (.node 52 [] .empty .empty) (.node 54 [] .empty .empty))) (.node 59 [] (.node 57 [] (.node 56 [] .empty .empty) (.node 58 [] .empty .empty)) (.node 61 [] (.node 60 [] .empty .empty) .empty))))) (.node 94 [] (.node 78 [] (.node 70 [] (.node 66 [] (.node 64 [] (.node 63 [] .empty .empty) (.node 65 [] .empty .empty)) (.node 68 [] (.node 67 [] .empty .empty) (.node 69 [] .empty .empty))) (.node 74 [] (.node 72 [] (.node 71 [] .empty .empty) (.node 73 [] .empty .empty)) (.node 76 [] (.node 75 [] .empty .empty) (.node 77 [] .empty .empty)))) (.node 86 [] (.node 82 [] (.node 80 [(0, (-2)), (1, (-1))] (.node 79 [] .empty .empty) (.node 81 [] .empty .empty)) (.node 84 [] (.node 83 [] .empty .empty) (.node 85 [] .empty .empty))) (.node 90 [] (.node 88 [] (.node 87 [] .empty .empty) (.node 89 [] .empty .empty)) (.node 92 [] (.node 91 [] .empty .empty) (.node 93 [] .empty .empty))))) (.node 110 [] (.node 102 [] (.node 98 [] (.node 96 [] (.node 95 [] .empty .empty) (.node 97 [] .empty .empty)) (.node 100 [] (.node 99 [] .empty .empty) (.node 101 [] .empty .empty))) (.node 106 [] (.node 104 [] (.node 103 [] .empty .empty) (.node 105 [] .empty .empty)) (.node 108 [] (.node 107 [] .empty .empty) (.node 109 [] .empty .empty)))) (.node 118 [] (.node 114 [] (.node 112 [] (.node 111 [] .empty .empty) (.node 113 [] .empty .empty)) (.node 116 [] (.node 115 [(0, (-1))] .empty .empty) (.node 117 [] .empty .empty))) (.node 122 [] (.node 120 [] (.node 119 [] .empty .empty) (.node 121 [] .empty .empty)) (.node 124 [] (.node 123 [] .empty .empty) .empty))))))
theorem tw_m4_snf_trivial : TrivialSNFRightInvCert 2 125 tw_m4_M tw_m4_R where
  validM := by rfl
  validR := by rfl
  right_inv := by rfl

def tw_cut2v2_1_M : SparseMat := (.node 12 [] (.node 6 [] (.node 3 [(3, (-1)), (8, 1), (9, (-2))] (.node 1 [(4, 1), (7, 1)] (.node 0 [] .empty .empty) (.node 2 [(2, (-1))] .empty .empty)) (.node 5 [(4, (-1)), (7, (-1))] (.node 4 [(6, (-1)), (7, 2)] .empty .empty) .empty)) (.node 9 [] (.node 8 [(1, 1)] (.node 7 [(0, 1)] .empty .empty) .empty) (.node 11 [(0, (-1))] (.node 10 [(2, 1)] .empty .empty) .empty))) (.node 19 [(0, 1), (1, (-2))] (.node 16 [(1, (-1))] (.node 14 [] (.node 13 [] .empty .empty) (.node 15 [(3, 1), (8, (-1)), (9, 2)] .empty .empty)) (.node 18 [] (.node 17 [] .empty .empty) .empty)) (.node 22 [] (.node 21 [] (.node 20 [(6, 1), (7, (-2))] .empty .empty) .empty) (.node 24 [] (.node 23 [(0, (-1)), (1, 2)] .empty .empty) .empty))))
def tw_cut2v2_1_P : SparseMat := (.node 12 [] (.node 6 [] (.node 3 [(3, (-1))] (.node 1 [(4, 1)] (.node 0 [] .empty .empty) (.node 2 [(2, (-1))] .empty .empty)) (.node 5 [(4, (-1))] (.node 4 [(5, (-1))] .empty .empty) .empty)) (.node 9 [] (.node 8 [(1, 1)] (.node 7 [(0, 1)] .empty .empty) .empty) (.node 11 [(0, (-1))] (.node 10 [(2, 1)] .empty .empty) .empty))) (.node 19 [(0, 1), (1, (-2))] (.node 16 [(1, (-1))] (.node 14 [] (.node 13 [] .empty .empty) (.node 15 [(3, 1)] .empty .empty)) (.node 18 [] (.node 17 [] .empty .empty) .empty)) (.node 22 [] (.node 21 [] (.node 20 [(5, 1)] .empty .empty) .empty) (.node 24 [] (.node 23 [(0, (-1)), (1, 2)] .empty .empty) .empty))))
def tw_cut2v2_1_Lp : SparseMat := (.node 3 [(3, (-1))] (.node 1 [(16, (-1))] (.node 0 [(16, (-2)), (23, (-1))] .empty .empty) (.node 2 [(2, (-1))] .empty .empty)) (.node 5 [(4, (-1))] (.node 4 [(1, 1)] .empty .empty) .empty))
def tw_cut2v2_1_Q : SparseMat := (.node 3 [(3, 1), (8, (-1)), (9, 2)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(6, 1), (7, (-2))] (.node 4 [(4, 1), (7, 1)] .empty .empty) .empty))
def tw_cut2v2_1_Rq : SparseMat := (.node 5 [] (.node 2 [(2, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty) (.node 4 [(4, 1)] (.node 3 [(3, 1)] .empty .empty) .empty)) (.node 8 [] (.node 7 [] (.node 6 [(5, 1)] .empty .empty) .empty) (.node 9 [] .empty .empty)))
theorem tw_cut2v2_1_snf_trivial : TrivialSNFFactorizationCert 25 10 6 tw_cut2v2_1_M tw_cut2v2_1_P tw_cut2v2_1_Lp tw_cut2v2_1_Q tw_cut2v2_1_Rq where
  validM := by rfl
  validP := by rfl
  validLp := by rfl
  validQ := by rfl
  validRq := by rfl
  factorization := by rfl
  left_inv_P := by rfl
  right_inv_Q := by rfl

def tw_cut2v2_2_M : SparseMat := (.node 12 [] (.node 6 [] (.node 3 [(3, 1), (8, (-1)), (9, 2)] (.node 1 [(4, (-1)), (7, (-1))] (.node 0 [] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(4, 1), (7, 1)] (.node 4 [(6, 1), (7, (-2))] .empty .empty) .empty)) (.node 9 [] (.node 8 [(1, (-1))] (.node 7 [(0, (-1))] .empty .empty) .empty) (.node 11 [(0, 1)] (.node 10 [(2, (-1))] .empty .empty) .empty))) (.node 19 [(0, (-1)), (1, 2)] (.node 16 [(1, 1)] (.node 14 [] (.node 13 [] .empty .empty) (.node 15 [(3, (-1)), (8, 1), (9, (-2))] .empty .empty)) (.node 18 [] (.node 17 [] .empty .empty) .empty)) (.node 22 [] (.node 21 [] (.node 20 [(6, (-1)), (7, 2)] .empty .empty) .empty) (.node 24 [] (.node 23 [(0, 1), (1, (-2))] .empty .empty) .empty))))
def tw_cut2v2_2_P : SparseMat := (.node 12 [] (.node 6 [] (.node 3 [(3, 1)] (.node 1 [(4, (-1))] (.node 0 [] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(4, 1)] (.node 4 [(5, 1)] .empty .empty) .empty)) (.node 9 [] (.node 8 [(1, (-1))] (.node 7 [(0, (-1))] .empty .empty) .empty) (.node 11 [(0, 1)] (.node 10 [(2, (-1))] .empty .empty) .empty))) (.node 19 [(0, (-1)), (1, 2)] (.node 16 [(1, 1)] (.node 14 [] (.node 13 [] .empty .empty) (.node 15 [(3, (-1))] .empty .empty)) (.node 18 [] (.node 17 [] .empty .empty) .empty)) (.node 22 [] (.node 21 [] (.node 20 [(5, (-1))] .empty .empty) .empty) (.node 24 [] (.node 23 [(0, 1), (1, (-2))] .empty .empty) .empty))))
def tw_cut2v2_2_Lp : SparseMat := (.node 3 [(3, 1)] (.node 1 [(16, 1)] (.node 0 [(16, 2), (23, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(4, 1)] (.node 4 [(1, (-1))] .empty .empty) .empty))
def tw_cut2v2_2_Q : SparseMat := (.node 3 [(3, 1), (8, (-1)), (9, 2)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(6, 1), (7, (-2))] (.node 4 [(4, 1), (7, 1)] .empty .empty) .empty))
def tw_cut2v2_2_Rq : SparseMat := (.node 5 [] (.node 2 [(2, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty) (.node 4 [(4, 1)] (.node 3 [(3, 1)] .empty .empty) .empty)) (.node 8 [] (.node 7 [] (.node 6 [(5, 1)] .empty .empty) .empty) (.node 9 [] .empty .empty)))
theorem tw_cut2v2_2_snf_trivial : TrivialSNFFactorizationCert 25 10 6 tw_cut2v2_2_M tw_cut2v2_2_P tw_cut2v2_2_Lp tw_cut2v2_2_Q tw_cut2v2_2_Rq where
  validM := by rfl
  validP := by rfl
  validLp := by rfl
  validQ := by rfl
  validRq := by rfl
  factorization := by rfl
  left_inv_P := by rfl
  right_inv_Q := by rfl

def tw_cut2v2_3_M : SparseMat := (.node 5 [] (.node 2 [(2, (-1)), (10, 1)] (.node 1 [(8, 1), (16, (-1)), (19, (-2)), (23, 2)] (.node 0 [(7, 1), (11, (-1)), (19, 1), (23, (-1))] .empty .empty) .empty) (.node 4 [(1, 1), (5, (-1))] (.node 3 [(3, (-1)), (15, 1)] .empty .empty) .empty)) (.node 8 [(3, 1), (15, (-1))] (.node 7 [(1, 1), (4, 2), (5, (-1)), (20, (-2))] (.node 6 [(4, (-1)), (20, 1)] .empty .empty) .empty) (.node 9 [(3, (-2)), (15, 2)] .empty .empty)))
def tw_cut2v2_3_P : SparseMat := (.node 5 [] (.node 2 [(1, (-1))] (.node 1 [(5, 1)] (.node 0 [(4, 1)] .empty .empty) .empty) (.node 4 [(0, 1)] (.node 3 [(2, (-1))] .empty .empty) .empty)) (.node 8 [(2, 1)] (.node 7 [(0, 1), (3, 2)] (.node 6 [(3, (-1))] .empty .empty) .empty) (.node 9 [(2, (-2))] .empty .empty)))
def tw_cut2v2_3_Lp : SparseMat := (.node 3 [(6, (-1))] (.node 1 [(2, (-1))] (.node 0 [(4, 1)] .empty .empty) (.node 2 [(3, (-1))] .empty .empty)) (.node 5 [(1, 1)] (.node 4 [(0, 1)] .empty .empty) .empty))
def tw_cut2v2_3_Q : SparseMat := (.node 3 [(4, 1), (20, (-1))] (.node 1 [(2, 1), (10, (-1))] (.node 0 [(1, 1), (5, (-1))] .empty .empty) (.node 2 [(3, 1), (15, (-1))] .empty .empty)) (.node 5 [(8, 1), (16, (-1)), (19, (-2)), (23, 2)] (.node 4 [(7, 1), (11, (-1)), (19, 1), (23, (-1))] .empty .empty) .empty))
def tw_cut2v2_3_Rq : SparseMat := (.node 12 [] (.node 6 [] (.node 3 [] (.node 1 [] (.node 0 [] .empty .empty) (.node 2 [] .empty .empty)) (.node 5 [(0, (-1))] (.node 4 [] .empty .empty) .empty)) (.node 9 [] (.node 8 [] (.node 7 [] .empty .empty) .empty) (.node 11 [] (.node 10 [(1, (-1))] .empty .empty) .empty))) (.node 19 [] (.node 16 [(4, (-2)), (5, (-1))] (.node 14 [] (.node 13 [] .empty .empty) (.node 15 [(2, (-1))] .empty .empty)) (.node 18 [] (.node 17 [] .empty .empty) .empty)) (.node 22 [] (.node 21 [] (.node 20 [(3, (-1))] .empty .empty) .empty) (.node 24 [] (.node 23 [(4, (-1))] .empty .empty) .empty))))
theorem tw_cut2v2_3_snf_trivial : TrivialSNFFactorizationCert 10 25 6 tw_cut2v2_3_M tw_cut2v2_3_P tw_cut2v2_3_Lp tw_cut2v2_3_Q tw_cut2v2_3_Rq where
  validM := by rfl
  validP := by rfl
  validLp := by rfl
  validQ := by rfl
  validRq := by rfl
  factorization := by rfl
  left_inv_P := by rfl
  right_inv_Q := by rfl

def sep_std_S0 : SparseMat := (.node 2 [(1, 1), (5, (-1))] (.node 1 [(2, (-1)), (10, 1)] (.node 0 [(7, 1), (11, (-1))] .empty .empty) .empty) (.node 4 [] (.node 3 [] .empty .empty) .empty))
def sep_std_S1 : SparseMat := (.node 2 [] (.node 1 [] (.node 0 [(19, 1), (23, (-1))] .empty .empty) .empty) (.node 4 [(3, 1), (15, (-1))] (.node 3 [(4, (-1)), (20, 1)] .empty .empty) .empty))
def sep_std_C0 : SparseMat := (.node 2 [] (.node 1 [] (.node 0 [] .empty .empty) .empty) (.node 4 [] (.node 3 [] .empty .empty) .empty))
def sep_std_C0_sub : SparseMat := .empty
def sep_std_C0_subInv : SparseMat := .empty
def sep_std_C0_K : SparseMat := (.node 2 [(2, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty) (.node 4 [(4, 1)] (.node 3 [(3, 1)] .empty .empty) .empty))
def sep_std_C0_Ksub : SparseMat := (.node 2 [(2, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty) (.node 4 [(4, 1)] (.node 3 [(3, 1)] .empty .empty) .empty))
def sep_std_C0_KsubInv : SparseMat := (.node 2 [(2, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty) (.node 4 [(4, 1)] (.node 3 [(3, 1)] .empty .empty) .empty))
theorem sep_std_C0_comb : isComb2Mod 2 0 0 5 sep_std_S0 sep_std_S1 sep_std_C0 = true := by rfl
theorem sep_std_C0_rank : ModPRankCert 2 5 25 0 sep_std_C0 sep_std_C0_sub sep_std_C0_subInv sep_std_C0_K sep_std_C0_Ksub sep_std_C0_KsubInv [] [] [0, 1, 2, 3, 4] where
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
def sep_std_C1 : SparseMat := (.node 2 [(1, 1), (5, 1)] (.node 1 [(2, 1), (10, 1)] (.node 0 [(7, 1), (11, 1)] .empty .empty) .empty) (.node 4 [] (.node 3 [] .empty .empty) .empty))
def sep_std_C1_sub : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty))
def sep_std_C1_subInv : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty))
def sep_std_C1_K : SparseMat := (.node 1 [(4, 1)] (.node 0 [(3, 1)] .empty .empty) .empty)
def sep_std_C1_Ksub : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty)
def sep_std_C1_KsubInv : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty)
theorem sep_std_C1_comb : isComb2Mod 2 1 0 5 sep_std_S0 sep_std_S1 sep_std_C1 = true := by rfl
theorem sep_std_C1_rank : ModPRankCert 2 5 25 3 sep_std_C1 sep_std_C1_sub sep_std_C1_subInv sep_std_C1_K sep_std_C1_Ksub sep_std_C1_KsubInv [2, 1, 0] [1, 2, 7] [3, 4] where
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
def sep_std_C2 : SparseMat := (.node 2 [] (.node 1 [] (.node 0 [(19, 1), (23, 1)] .empty .empty) .empty) (.node 4 [(3, 1), (15, 1)] (.node 3 [(4, 1), (20, 1)] .empty .empty) .empty))
def sep_std_C2_sub : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty))
def sep_std_C2_subInv : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty))
def sep_std_C2_K : SparseMat := (.node 1 [(2, 1)] (.node 0 [(1, 1)] .empty .empty) .empty)
def sep_std_C2_Ksub : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty)
def sep_std_C2_KsubInv : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty)
theorem sep_std_C2_comb : isComb2Mod 2 0 1 5 sep_std_S0 sep_std_S1 sep_std_C2 = true := by rfl
theorem sep_std_C2_rank : ModPRankCert 2 5 25 3 sep_std_C2 sep_std_C2_sub sep_std_C2_subInv sep_std_C2_K sep_std_C2_Ksub sep_std_C2_KsubInv [4, 3, 0] [3, 4, 19] [1, 2] where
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
def sep_std_C3 : SparseMat := (.node 2 [(1, 1), (5, 1)] (.node 1 [(2, 1), (10, 1)] (.node 0 [(7, 1), (11, 1), (19, 1), (23, 1)] .empty .empty) .empty) (.node 4 [(3, 1), (15, 1)] (.node 3 [(4, 1), (20, 1)] .empty .empty) .empty))
def sep_std_C3_sub : SparseMat := (.node 2 [(2, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty) (.node 4 [(4, 1)] (.node 3 [(3, 1)] .empty .empty) .empty))
def sep_std_C3_subInv : SparseMat := (.node 2 [(2, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty) (.node 4 [(4, 1)] (.node 3 [(3, 1)] .empty .empty) .empty))
def sep_std_C3_K : SparseMat := .empty
def sep_std_C3_Ksub : SparseMat := .empty
def sep_std_C3_KsubInv : SparseMat := .empty
theorem sep_std_C3_comb : isComb2Mod 2 1 1 5 sep_std_S0 sep_std_S1 sep_std_C3 = true := by rfl
theorem sep_std_C3_rank : ModPRankCert 2 5 25 5 sep_std_C3 sep_std_C3_sub sep_std_C3_subInv sep_std_C3_K sep_std_C3_Ksub sep_std_C3_KsubInv [2, 1, 4, 3, 0] [1, 2, 3, 4, 7] [] where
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
def sep_tw_S0 : SparseMat := (.node 2 [(1, 1), (5, (-1))] (.node 1 [(2, (-1)), (10, 1)] (.node 0 [(7, 1), (11, (-1)), (19, 1), (23, (-1))] .empty .empty) .empty) (.node 4 [(3, 1), (15, (-1))] (.node 3 [(4, (-1)), (20, 1)] .empty .empty) .empty))
def sep_tw_S1 : SparseMat := (.node 2 [] (.node 1 [(3, (-1)), (15, 1)] (.node 0 [(8, 1), (16, (-1)), (19, (-2)), (23, 2)] .empty .empty) .empty) (.node 4 [(3, (-2)), (15, 2)] (.node 3 [(1, 1), (4, 2), (5, (-1)), (20, (-2))] .empty .empty) .empty))
def sep_tw_C0 : SparseMat := (.node 2 [] (.node 1 [] (.node 0 [] .empty .empty) .empty) (.node 4 [] (.node 3 [] .empty .empty) .empty))
def sep_tw_C0_sub : SparseMat := .empty
def sep_tw_C0_subInv : SparseMat := .empty
def sep_tw_C0_K : SparseMat := (.node 2 [(2, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty) (.node 4 [(4, 1)] (.node 3 [(3, 1)] .empty .empty) .empty))
def sep_tw_C0_Ksub : SparseMat := (.node 2 [(2, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty) (.node 4 [(4, 1)] (.node 3 [(3, 1)] .empty .empty) .empty))
def sep_tw_C0_KsubInv : SparseMat := (.node 2 [(2, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty) (.node 4 [(4, 1)] (.node 3 [(3, 1)] .empty .empty) .empty))
theorem sep_tw_C0_comb : isComb2Mod 2 0 0 5 sep_tw_S0 sep_tw_S1 sep_tw_C0 = true := by rfl
theorem sep_tw_C0_rank : ModPRankCert 2 5 25 0 sep_tw_C0 sep_tw_C0_sub sep_tw_C0_subInv sep_tw_C0_K sep_tw_C0_Ksub sep_tw_C0_KsubInv [] [] [0, 1, 2, 3, 4] where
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
def sep_tw_C1 : SparseMat := (.node 2 [(1, 1), (5, 1)] (.node 1 [(2, 1), (10, 1)] (.node 0 [(7, 1), (11, 1), (19, 1), (23, 1)] .empty .empty) .empty) (.node 4 [(3, 1), (15, 1)] (.node 3 [(4, 1), (20, 1)] .empty .empty) .empty))
def sep_tw_C1_sub : SparseMat := (.node 2 [(2, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty) (.node 4 [(4, 1)] (.node 3 [(3, 1)] .empty .empty) .empty))
def sep_tw_C1_subInv : SparseMat := (.node 2 [(2, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty) (.node 4 [(4, 1)] (.node 3 [(3, 1)] .empty .empty) .empty))
def sep_tw_C1_K : SparseMat := .empty
def sep_tw_C1_Ksub : SparseMat := .empty
def sep_tw_C1_KsubInv : SparseMat := .empty
theorem sep_tw_C1_comb : isComb2Mod 2 1 0 5 sep_tw_S0 sep_tw_S1 sep_tw_C1 = true := by rfl
theorem sep_tw_C1_rank : ModPRankCert 2 5 25 5 sep_tw_C1 sep_tw_C1_sub sep_tw_C1_subInv sep_tw_C1_K sep_tw_C1_Ksub sep_tw_C1_KsubInv [2, 1, 4, 3, 0] [1, 2, 3, 4, 7] [] where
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
def sep_tw_C2 : SparseMat := (.node 2 [] (.node 1 [(3, 1), (15, 1)] (.node 0 [(8, 1), (16, 1)] .empty .empty) .empty) (.node 4 [] (.node 3 [(1, 1), (5, 1)] .empty .empty) .empty))
def sep_tw_C2_sub : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty))
def sep_tw_C2_subInv : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty))
def sep_tw_C2_K : SparseMat := (.node 1 [(4, 1)] (.node 0 [(2, 1)] .empty .empty) .empty)
def sep_tw_C2_Ksub : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty)
def sep_tw_C2_KsubInv : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty)
theorem sep_tw_C2_comb : isComb2Mod 2 0 1 5 sep_tw_S0 sep_tw_S1 sep_tw_C2 = true := by rfl
theorem sep_tw_C2_rank : ModPRankCert 2 5 25 3 sep_tw_C2 sep_tw_C2_sub sep_tw_C2_subInv sep_tw_C2_K sep_tw_C2_Ksub sep_tw_C2_KsubInv [3, 1, 0] [1, 3, 8] [2, 4] where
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
def sep_tw_C3 : SparseMat := (.node 2 [(1, 1), (5, 1)] (.node 1 [(2, 1), (3, 1), (10, 1), (15, 1)] (.node 0 [(7, 1), (8, 1), (11, 1), (16, 1), (19, 1), (23, 1)] .empty .empty) .empty) (.node 4 [(3, 1), (15, 1)] (.node 3 [(1, 1), (4, 1), (5, 1), (20, 1)] .empty .empty) .empty))
def sep_tw_C3_sub : SparseMat := (.node 2 [(2, 1)] (.node 1 [(1, 1), (2, 1)] (.node 0 [(0, 1)] .empty .empty) .empty) (.node 4 [(4, 1)] (.node 3 [(0, 1), (3, 1)] .empty .empty) .empty))
def sep_tw_C3_subInv : SparseMat := (.node 2 [(2, 1)] (.node 1 [(1, 1), (2, 1)] (.node 0 [(0, 1)] .empty .empty) .empty) (.node 4 [(4, 1)] (.node 3 [(0, 1), (3, 1)] .empty .empty) .empty))
def sep_tw_C3_K : SparseMat := .empty
def sep_tw_C3_Ksub : SparseMat := .empty
def sep_tw_C3_KsubInv : SparseMat := .empty
theorem sep_tw_C3_comb : isComb2Mod 2 1 1 5 sep_tw_S0 sep_tw_S1 sep_tw_C3 = true := by rfl
theorem sep_tw_C3_rank : ModPRankCert 2 5 25 5 sep_tw_C3 sep_tw_C3_sub sep_tw_C3_subInv sep_tw_C3_K sep_tw_C3_Ksub sep_tw_C3_KsubInv [2, 1, 4, 3, 0] [1, 2, 3, 4, 7] [] where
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
def sep_stdRank : Fin 4 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 5
def sep_twRank : Fin 4 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 5
theorem sep_rank_count_ne :
    (fin4Coords.filter (fun a => sep_stdRank a == 5)).length ≠
    (fin4Coords.filter (fun b => sep_twRank b == 5)).length := by decide
theorem sep_no_mod2_rank_preserving_equiv
    (f g : Fin 4 → Fin 4)
    (h_fg : ∀ b, b ∈ fin4Coords → f (g b) = b)
    (h_gf : ∀ a, a ∈ fin4Coords → g (f a) = a)
    (h_rank : ∀ a, a ∈ fin4Coords → sep_twRank (f a) = sep_stdRank a) : False := by
  exact not_rank_preserving_bijection_of_count_ne fin4Coords fin4Coords
    sep_stdRank sep_twRank 5 sep_rank_count_ne f g
    (fun a _ => mem_fin4Coords (f a))
    (fun b _ => mem_fin4Coords (g b))
    h_fg h_gf (by decide) (by decide) h_rank


end NilplieCert.Sunflower5Cert
