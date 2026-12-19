import NilplieCert.Prelude

namespace NilplieCert.TwoK3Cert
open NilplieCert


def std_m1_M : SparseMat := (.node 3 [(59, 1), (69, (-1))] (.node 1 [(4, (-1)), (24, 1)] (.node 0 [(16, 1), (26, (-1))] .empty .empty) (.node 2 [(2, 1), (12, (-1))] .empty .empty)) (.node 5 [(45, 1), (55, (-1))] (.node 4 [(47, (-1)), (67, 1)] .empty .empty) .empty))
def std_m1_R : SparseMat := (.node 36 [] (.node 18 [] (.node 9 [] (.node 4 [] (.node 2 [(2, 1)] (.node 1 [] (.node 0 [] .empty .empty) .empty) (.node 3 [] .empty .empty)) (.node 7 [] (.node 6 [] (.node 5 [] .empty .empty) .empty) (.node 8 [] .empty .empty))) (.node 14 [] (.node 12 [] (.node 11 [] (.node 10 [] .empty .empty) .empty) (.node 13 [] .empty .empty)) (.node 16 [] (.node 15 [] .empty .empty) (.node 17 [] .empty .empty)))) (.node 27 [] (.node 23 [] (.node 21 [] (.node 20 [] (.node 19 [] .empty .empty) .empty) (.node 22 [] .empty .empty)) (.node 25 [] (.node 24 [(1, 1)] .empty .empty) (.node 26 [(0, (-1))] .empty .empty))) (.node 32 [] (.node 30 [] (.node 29 [] (.node 28 [] .empty .empty) .empty) (.node 31 [] .empty .empty)) (.node 34 [] (.node 33 [] .empty .empty) (.node 35 [] .empty .empty))))) (.node 54 [] (.node 45 [] (.node 41 [] (.node 39 [] (.node 38 [] (.node 37 [] .empty .empty) .empty) (.node 40 [] .empty .empty)) (.node 43 [] (.node 42 [] .empty .empty) (.node 44 [] .empty .empty))) (.node 50 [] (.node 48 [] (.node 47 [] (.node 46 [] .empty .empty) .empty) (.node 49 [] .empty .empty)) (.node 52 [] (.node 51 [] .empty .empty) (.node 53 [] .empty .empty)))) (.node 63 [] (.node 59 [] (.node 57 [] (.node 56 [] (.node 55 [(5, (-1))] .empty .empty) .empty) (.node 58 [] .empty .empty)) (.node 61 [] (.node 60 [] .empty .empty) (.node 62 [] .empty .empty))) (.node 68 [] (.node 66 [] (.node 65 [] (.node 64 [] .empty .empty) .empty) (.node 67 [(4, 1)] .empty .empty)) (.node 70 [] (.node 69 [(3, (-1))] .empty .empty) (.node 71 [] .empty .empty))))))
theorem std_m1_snf_trivial : TrivialSNFRightInvCert 6 72 std_m1_M std_m1_R where
  validM := by rfl
  validR := by rfl
  right_inv := by rfl

def std_m2_M : SparseMat := (.node 3 [(59, (-1)), (69, 1)] (.node 1 [(4, 1), (24, (-1))] (.node 0 [(16, (-1)), (26, 1)] .empty .empty) (.node 2 [(2, (-1)), (12, 1)] .empty .empty)) (.node 5 [(45, (-1)), (55, 1)] (.node 4 [(47, 1), (67, (-1))] .empty .empty) .empty))
def std_m2_R : SparseMat := (.node 36 [] (.node 18 [] (.node 9 [] (.node 4 [] (.node 2 [(2, (-1))] (.node 1 [] (.node 0 [] .empty .empty) .empty) (.node 3 [] .empty .empty)) (.node 7 [] (.node 6 [] (.node 5 [] .empty .empty) .empty) (.node 8 [] .empty .empty))) (.node 14 [] (.node 12 [] (.node 11 [] (.node 10 [] .empty .empty) .empty) (.node 13 [] .empty .empty)) (.node 16 [] (.node 15 [] .empty .empty) (.node 17 [] .empty .empty)))) (.node 27 [] (.node 23 [] (.node 21 [] (.node 20 [] (.node 19 [] .empty .empty) .empty) (.node 22 [] .empty .empty)) (.node 25 [] (.node 24 [(1, (-1))] .empty .empty) (.node 26 [(0, 1)] .empty .empty))) (.node 32 [] (.node 30 [] (.node 29 [] (.node 28 [] .empty .empty) .empty) (.node 31 [] .empty .empty)) (.node 34 [] (.node 33 [] .empty .empty) (.node 35 [] .empty .empty))))) (.node 54 [] (.node 45 [] (.node 41 [] (.node 39 [] (.node 38 [] (.node 37 [] .empty .empty) .empty) (.node 40 [] .empty .empty)) (.node 43 [] (.node 42 [] .empty .empty) (.node 44 [] .empty .empty))) (.node 50 [] (.node 48 [] (.node 47 [] (.node 46 [] .empty .empty) .empty) (.node 49 [] .empty .empty)) (.node 52 [] (.node 51 [] .empty .empty) (.node 53 [] .empty .empty)))) (.node 63 [] (.node 59 [] (.node 57 [] (.node 56 [] (.node 55 [(5, 1)] .empty .empty) .empty) (.node 58 [] .empty .empty)) (.node 61 [] (.node 60 [] .empty .empty) (.node 62 [] .empty .empty))) (.node 68 [] (.node 66 [] (.node 65 [] (.node 64 [] .empty .empty) .empty) (.node 67 [(4, (-1))] .empty .empty)) (.node 70 [] (.node 69 [(3, 1)] .empty .empty) (.node 71 [] .empty .empty))))))
theorem std_m2_snf_trivial : TrivialSNFRightInvCert 6 72 std_m2_M std_m2_R where
  validM := by rfl
  validR := by rfl
  right_inv := by rfl

def std_m3_M : SparseMat := (.node 3 [(59, 1), (69, (-1))] (.node 1 [(4, (-1)), (24, 1)] (.node 0 [(16, 1), (26, (-1))] .empty .empty) (.node 2 [(2, 1), (12, (-1))] .empty .empty)) (.node 5 [(45, 1), (55, (-1))] (.node 4 [(47, (-1)), (67, 1)] .empty .empty) .empty))
def std_m3_R : SparseMat := (.node 36 [] (.node 18 [] (.node 9 [] (.node 4 [] (.node 2 [(2, 1)] (.node 1 [] (.node 0 [] .empty .empty) .empty) (.node 3 [] .empty .empty)) (.node 7 [] (.node 6 [] (.node 5 [] .empty .empty) .empty) (.node 8 [] .empty .empty))) (.node 14 [] (.node 12 [] (.node 11 [] (.node 10 [] .empty .empty) .empty) (.node 13 [] .empty .empty)) (.node 16 [] (.node 15 [] .empty .empty) (.node 17 [] .empty .empty)))) (.node 27 [] (.node 23 [] (.node 21 [] (.node 20 [] (.node 19 [] .empty .empty) .empty) (.node 22 [] .empty .empty)) (.node 25 [] (.node 24 [(1, 1)] .empty .empty) (.node 26 [(0, (-1))] .empty .empty))) (.node 32 [] (.node 30 [] (.node 29 [] (.node 28 [] .empty .empty) .empty) (.node 31 [] .empty .empty)) (.node 34 [] (.node 33 [] .empty .empty) (.node 35 [] .empty .empty))))) (.node 54 [] (.node 45 [] (.node 41 [] (.node 39 [] (.node 38 [] (.node 37 [] .empty .empty) .empty) (.node 40 [] .empty .empty)) (.node 43 [] (.node 42 [] .empty .empty) (.node 44 [] .empty .empty))) (.node 50 [] (.node 48 [] (.node 47 [] (.node 46 [] .empty .empty) .empty) (.node 49 [] .empty .empty)) (.node 52 [] (.node 51 [] .empty .empty) (.node 53 [] .empty .empty)))) (.node 63 [] (.node 59 [] (.node 57 [] (.node 56 [] (.node 55 [(5, (-1))] .empty .empty) .empty) (.node 58 [] .empty .empty)) (.node 61 [] (.node 60 [] .empty .empty) (.node 62 [] .empty .empty))) (.node 68 [] (.node 66 [] (.node 65 [] (.node 64 [] .empty .empty) .empty) (.node 67 [(4, 1)] .empty .empty)) (.node 70 [] (.node 69 [(3, (-1))] .empty .empty) (.node 71 [] .empty .empty))))))
theorem std_m3_snf_trivial : TrivialSNFRightInvCert 6 72 std_m3_M std_m3_R where
  validM := by rfl
  validR := by rfl
  right_inv := by rfl

def std_m4_M : SparseMat := (.node 1 [(137, 1), (142, (-1)), (167, (-1)), (177, 1), (202, 1), (207, (-1))] (.node 0 [(8, 1), (13, (-1)), (38, (-1)), (48, 1), (73, 1), (78, (-1))] .empty .empty) .empty)
def std_m4_R : SparseMat := (.node 108 [] (.node 54 [] (.node 27 [] (.node 13 [] (.node 6 [] (.node 3 [] (.node 1 [] (.node 0 [] .empty .empty) (.node 2 [] .empty .empty)) (.node 5 [] (.node 4 [] .empty .empty) .empty)) (.node 10 [] (.node 8 [] (.node 7 [] .empty .empty) (.node 9 [] .empty .empty)) (.node 12 [] (.node 11 [] .empty .empty) .empty))) (.node 20 [] (.node 17 [] (.node 15 [] (.node 14 [] .empty .empty) (.node 16 [] .empty .empty)) (.node 19 [] (.node 18 [] .empty .empty) .empty)) (.node 24 [] (.node 22 [] (.node 21 [] .empty .empty) (.node 23 [] .empty .empty)) (.node 26 [] (.node 25 [] .empty .empty) .empty)))) (.node 41 [] (.node 34 [] (.node 31 [] (.node 29 [] (.node 28 [] .empty .empty) (.node 30 [] .empty .empty)) (.node 33 [] (.node 32 [] .empty .empty) .empty)) (.node 38 [] (.node 36 [] (.node 35 [] .empty .empty) (.node 37 [] .empty .empty)) (.node 40 [] (.node 39 [] .empty .empty) .empty))) (.node 48 [] (.node 45 [] (.node 43 [] (.node 42 [] .empty .empty) (.node 44 [] .empty .empty)) (.node 47 [] (.node 46 [] .empty .empty) .empty)) (.node 51 [] (.node 50 [] (.node 49 [] .empty .empty) .empty) (.node 53 [] (.node 52 [] .empty .empty) .empty))))) (.node 81 [] (.node 68 [] (.node 61 [] (.node 58 [] (.node 56 [] (.node 55 [] .empty .empty) (.node 57 [] .empty .empty)) (.node 60 [] (.node 59 [] .empty .empty) .empty)) (.node 65 [] (.node 63 [] (.node 62 [] .empty .empty) (.node 64 [] .empty .empty)) (.node 67 [] (.node 66 [] .empty .empty) .empty))) (.node 75 [] (.node 72 [] (.node 70 [] (.node 69 [] .empty .empty) (.node 71 [] .empty .empty)) (.node 74 [] (.node 73 [] .empty .empty) .empty)) (.node 78 [(0, (-1))] (.node 77 [] (.node 76 [] .empty .empty) .empty) (.node 80 [] (.node 79 [] .empty .empty) .empty)))) (.node 95 [] (.node 88 [] (.node 85 [] (.node 83 [] (.node 82 [] .empty .empty) (.node 84 [] .empty .empty)) (.node 87 [] (.node 86 [] .empty .empty) .empty)) (.node 92 [] (.node 90 [] (.node 89 [] .empty .empty) (.node 91 [] .empty .empty)) (.node 94 [] (.node 93 [] .empty .empty) .empty))) (.node 102 [] (.node 99 [] (.node 97 [] (.node 96 [] .empty .empty) (.node 98 [] .empty .empty)) (.node 101 [] (.node 100 [] .empty .empty) .empty)) (.node 105 [] (.node 104 [] (.node 103 [] .empty .empty) .empty) (.node 107 [] (.node 106 [] .empty .empty) .empty)))))) (.node 162 [] (.node 135 [] (.node 122 [] (.node 115 [] (.node 112 [] (.node 110 [] (.node 109 [] .empty .empty) (.node 111 [] .empty .empty)) (.node 114 [] (.node 113 [] .empty .empty) .empty)) (.node 119 [] (.node 117 [] (.node 116 [] .empty .empty) (.node 118 [] .empty .empty)) (.node 121 [] (.node 120 [] .empty .empty) .empty))) (.node 129 [] (.node 126 [] (.node 124 [] (.node 123 [] .empty .empty) (.node 125 [] .empty .empty)) (.node 128 [] (.node 127 [] .empty .empty) .empty)) (.node 132 [] (.node 131 [] (.node 130 [] .empty .empty) .empty) (.node 134 [] (.node 133 [] .empty .empty) .empty)))) (.node 149 [] (.node 142 [] (.node 139 [] (.node 137 [] (.node 136 [] .empty .empty) (.node 138 [] .empty .empty)) (.node 141 [] (.node 140 [] .empty .empty) .empty)) (.node 146 [] (.node 144 [] (.node 143 [] .empty .empty) (.node 145 [] .empty .empty)) (.node 148 [] (.node 147 [] .empty .empty) .empty))) (.node 156 [] (.node 153 [] (.node 151 [] (.node 150 [] .empty .empty) (.node 152 [] .empty .empty)) (.node 155 [] (.node 154 [] .empty .empty) .empty)) (.node 159 [] (.node 158 [] (.node 157 [] .empty .empty) .empty) (.node 161 [] (.node 160 [] .empty .empty) .empty))))) (.node 189 [] (.node 176 [] (.node 169 [] (.node 166 [] (.node 164 [] (.node 163 [] .empty .empty) (.node 165 [] .empty .empty)) (.node 168 [] (.node 167 [] .empty .empty) .empty)) (.node 173 [] (.node 171 [] (.node 170 [] .empty .empty) (.node 172 [] .empty .empty)) (.node 175 [] (.node 174 [] .empty .empty) .empty))) (.node 183 [] (.node 180 [] (.node 178 [] (.node 177 [] .empty .empty) (.node 179 [] .empty .empty)) (.node 182 [] (.node 181 [] .empty .empty) .empty)) (.node 186 [] (.node 185 [] (.node 184 [] .empty .empty) .empty) (.node 188 [] (.node 187 [] .empty .empty) .empty)))) (.node 203 [] (.node 196 [] (.node 193 [] (.node 191 [] (.node 190 [] .empty .empty) (.node 192 [] .empty .empty)) (.node 195 [] (.node 194 [] .empty .empty) .empty)) (.node 200 [] (.node 198 [] (.node 197 [] .empty .empty) (.node 199 [] .empty .empty)) (.node 202 [] (.node 201 [] .empty .empty) .empty))) (.node 210 [] (.node 207 [(1, (-1))] (.node 205 [] (.node 204 [] .empty .empty) (.node 206 [] .empty .empty)) (.node 209 [] (.node 208 [] .empty .empty) .empty)) (.node 213 [] (.node 212 [] (.node 211 [] .empty .empty) .empty) (.node 215 [] (.node 214 [] .empty .empty) .empty)))))))
theorem std_m4_snf_trivial : TrivialSNFRightInvCert 2 216 std_m4_M std_m4_R where
  validM := by rfl
  validR := by rfl
  right_inv := by rfl

def std_cut2v2_1_M : SparseMat := (.node 18 [] (.node 9 [] (.node 4 [] (.node 2 [(2, (-1))] (.node 1 [(4, 1)] (.node 0 [] .empty .empty) .empty) (.node 3 [] .empty .empty)) (.node 7 [] (.node 6 [(4, (-1))] (.node 5 [] .empty .empty) .empty) (.node 8 [(0, 1)] .empty .empty))) (.node 14 [] (.node 12 [(2, 1)] (.node 11 [] (.node 10 [] .empty .empty) .empty) (.node 13 [(0, (-1))] .empty .empty)) (.node 16 [] (.node 15 [] .empty .empty) (.node 17 [] .empty .empty)))) (.node 27 [(11, (-1))] (.node 23 [(9, (-1))] (.node 21 [] (.node 20 [] (.node 19 [] .empty .empty) .empty) (.node 22 [(11, 1)] .empty .empty)) (.node 25 [] (.node 24 [] .empty .empty) (.node 26 [] .empty .empty))) (.node 32 [] (.node 30 [] (.node 29 [(7, 1)] (.node 28 [] .empty .empty) .empty) (.node 31 [] .empty .empty)) (.node 34 [(7, (-1))] (.node 33 [(9, 1)] .empty .empty) (.node 35 [] .empty .empty)))))
def std_cut2v2_1_P : SparseMat := (.node 18 [] (.node 9 [] (.node 4 [] (.node 2 [(1, (-1))] (.node 1 [(2, 1)] (.node 0 [] .empty .empty) .empty) (.node 3 [] .empty .empty)) (.node 7 [] (.node 6 [(2, (-1))] (.node 5 [] .empty .empty) .empty) (.node 8 [(0, 1)] .empty .empty))) (.node 14 [] (.node 12 [(1, 1)] (.node 11 [] (.node 10 [] .empty .empty) .empty) (.node 13 [(0, (-1))] .empty .empty)) (.node 16 [] (.node 15 [] .empty .empty) (.node 17 [] .empty .empty)))) (.node 27 [(5, (-1))] (.node 23 [(4, (-1))] (.node 21 [] (.node 20 [] (.node 19 [] .empty .empty) .empty) (.node 22 [(5, 1)] .empty .empty)) (.node 25 [] (.node 24 [] .empty .empty) (.node 26 [] .empty .empty))) (.node 32 [] (.node 30 [] (.node 29 [(3, 1)] (.node 28 [] .empty .empty) .empty) (.node 31 [] .empty .empty)) (.node 34 [(3, (-1))] (.node 33 [(4, 1)] .empty .empty) (.node 35 [] .empty .empty)))))
def std_cut2v2_1_Lp : SparseMat := (.node 3 [(34, (-1))] (.node 1 [(12, 1)] (.node 0 [(13, (-1))] .empty .empty) (.node 2 [(1, 1)] .empty .empty)) (.node 5 [(27, (-1))] (.node 4 [(33, 1)] .empty .empty) .empty))
def std_cut2v2_1_Q : SparseMat := (.node 3 [(7, 1)] (.node 1 [(2, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(4, 1)] .empty .empty)) (.node 5 [(11, 1)] (.node 4 [(9, 1)] .empty .empty) .empty))
def std_cut2v2_1_Rq : SparseMat := (.node 6 [] (.node 3 [] (.node 1 [] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(1, 1)] .empty .empty)) (.node 5 [] (.node 4 [(2, 1)] .empty .empty) .empty)) (.node 9 [(4, 1)] (.node 8 [] (.node 7 [(3, 1)] .empty .empty) .empty) (.node 11 [(5, 1)] (.node 10 [] .empty .empty) .empty)))
theorem std_cut2v2_1_snf_trivial : TrivialSNFFactorizationCert 36 12 6 std_cut2v2_1_M std_cut2v2_1_P std_cut2v2_1_Lp std_cut2v2_1_Q std_cut2v2_1_Rq where
  validM := by rfl
  validP := by rfl
  validLp := by rfl
  validQ := by rfl
  validRq := by rfl
  factorization := by rfl
  left_inv_P := by rfl
  right_inv_Q := by rfl

def std_cut2v2_2_M : SparseMat := (.node 18 [] (.node 9 [] (.node 4 [] (.node 2 [(2, 1)] (.node 1 [(4, (-1))] (.node 0 [] .empty .empty) .empty) (.node 3 [] .empty .empty)) (.node 7 [] (.node 6 [(4, 1)] (.node 5 [] .empty .empty) .empty) (.node 8 [(0, (-1))] .empty .empty))) (.node 14 [] (.node 12 [(2, (-1))] (.node 11 [] (.node 10 [] .empty .empty) .empty) (.node 13 [(0, 1)] .empty .empty)) (.node 16 [] (.node 15 [] .empty .empty) (.node 17 [] .empty .empty)))) (.node 27 [(11, 1)] (.node 23 [(9, 1)] (.node 21 [] (.node 20 [] (.node 19 [] .empty .empty) .empty) (.node 22 [(11, (-1))] .empty .empty)) (.node 25 [] (.node 24 [] .empty .empty) (.node 26 [] .empty .empty))) (.node 32 [] (.node 30 [] (.node 29 [(7, (-1))] (.node 28 [] .empty .empty) .empty) (.node 31 [] .empty .empty)) (.node 34 [(7, 1)] (.node 33 [(9, (-1))] .empty .empty) (.node 35 [] .empty .empty)))))
def std_cut2v2_2_P : SparseMat := (.node 18 [] (.node 9 [] (.node 4 [] (.node 2 [(1, 1)] (.node 1 [(2, (-1))] (.node 0 [] .empty .empty) .empty) (.node 3 [] .empty .empty)) (.node 7 [] (.node 6 [(2, 1)] (.node 5 [] .empty .empty) .empty) (.node 8 [(0, (-1))] .empty .empty))) (.node 14 [] (.node 12 [(1, (-1))] (.node 11 [] (.node 10 [] .empty .empty) .empty) (.node 13 [(0, 1)] .empty .empty)) (.node 16 [] (.node 15 [] .empty .empty) (.node 17 [] .empty .empty)))) (.node 27 [(5, 1)] (.node 23 [(4, 1)] (.node 21 [] (.node 20 [] (.node 19 [] .empty .empty) .empty) (.node 22 [(5, (-1))] .empty .empty)) (.node 25 [] (.node 24 [] .empty .empty) (.node 26 [] .empty .empty))) (.node 32 [] (.node 30 [] (.node 29 [(3, (-1))] (.node 28 [] .empty .empty) .empty) (.node 31 [] .empty .empty)) (.node 34 [(3, 1)] (.node 33 [(4, (-1))] .empty .empty) (.node 35 [] .empty .empty)))))
def std_cut2v2_2_Lp : SparseMat := (.node 3 [(34, 1)] (.node 1 [(12, (-1))] (.node 0 [(13, 1)] .empty .empty) (.node 2 [(1, (-1))] .empty .empty)) (.node 5 [(27, 1)] (.node 4 [(33, (-1))] .empty .empty) .empty))
def std_cut2v2_2_Q : SparseMat := (.node 3 [(7, 1)] (.node 1 [(2, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(4, 1)] .empty .empty)) (.node 5 [(11, 1)] (.node 4 [(9, 1)] .empty .empty) .empty))
def std_cut2v2_2_Rq : SparseMat := (.node 6 [] (.node 3 [] (.node 1 [] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(1, 1)] .empty .empty)) (.node 5 [] (.node 4 [(2, 1)] .empty .empty) .empty)) (.node 9 [(4, 1)] (.node 8 [] (.node 7 [(3, 1)] .empty .empty) .empty) (.node 11 [(5, 1)] (.node 10 [] .empty .empty) .empty)))
theorem std_cut2v2_2_snf_trivial : TrivialSNFFactorizationCert 36 12 6 std_cut2v2_2_M std_cut2v2_2_P std_cut2v2_2_Lp std_cut2v2_2_Q std_cut2v2_2_Rq where
  validM := by rfl
  validP := by rfl
  validLp := by rfl
  validQ := by rfl
  validRq := by rfl
  factorization := by rfl
  left_inv_P := by rfl
  right_inv_Q := by rfl

def std_cut2v2_3_M : SparseMat := (.node 6 [] (.node 3 [] (.node 1 [] (.node 0 [(8, 1), (13, (-1))] .empty .empty) (.node 2 [(2, (-1)), (12, 1)] .empty .empty)) (.node 5 [] (.node 4 [(1, 1), (6, (-1))] .empty .empty) .empty)) (.node 9 [(23, (-1)), (33, 1)] (.node 8 [] (.node 7 [(29, 1), (34, (-1))] .empty .empty) .empty) (.node 11 [(22, 1), (27, (-1))] (.node 10 [] .empty .empty) .empty)))
def std_cut2v2_3_P : SparseMat := (.node 6 [] (.node 3 [] (.node 1 [] (.node 0 [(2, 1)] .empty .empty) (.node 2 [(1, (-1))] .empty .empty)) (.node 5 [] (.node 4 [(0, 1)] .empty .empty) .empty)) (.node 9 [(4, (-1))] (.node 8 [] (.node 7 [(5, 1)] .empty .empty) .empty) (.node 11 [(3, 1)] (.node 10 [] .empty .empty) .empty)))
def std_cut2v2_3_Lp : SparseMat := (.node 3 [(11, 1)] (.node 1 [(2, (-1))] (.node 0 [(4, 1)] .empty .empty) (.node 2 [(0, 1)] .empty .empty)) (.node 5 [(7, 1)] (.node 4 [(9, (-1))] .empty .empty) .empty))
def std_cut2v2_3_Q : SparseMat := (.node 3 [(22, 1), (27, (-1))] (.node 1 [(2, 1), (12, (-1))] (.node 0 [(1, 1), (6, (-1))] .empty .empty) (.node 2 [(8, 1), (13, (-1))] .empty .empty)) (.node 5 [(29, 1), (34, (-1))] (.node 4 [(23, 1), (33, (-1))] .empty .empty) .empty))
def std_cut2v2_3_Rq : SparseMat := (.node 18 [] (.node 9 [] (.node 4 [] (.node 2 [] (.node 1 [] (.node 0 [] .empty .empty) .empty) (.node 3 [] .empty .empty)) (.node 7 [] (.node 6 [(0, (-1))] (.node 5 [] .empty .empty) .empty) (.node 8 [] .empty .empty))) (.node 14 [] (.node 12 [(1, (-1))] (.node 11 [] (.node 10 [] .empty .empty) .empty) (.node 13 [(2, (-1))] .empty .empty)) (.node 16 [] (.node 15 [] .empty .empty) (.node 17 [] .empty .empty)))) (.node 27 [(3, (-1))] (.node 23 [] (.node 21 [] (.node 20 [] (.node 19 [] .empty .empty) .empty) (.node 22 [] .empty .empty)) (.node 25 [] (.node 24 [] .empty .empty) (.node 26 [] .empty .empty))) (.node 32 [] (.node 30 [] (.node 29 [] (.node 28 [] .empty .empty) .empty) (.node 31 [] .empty .empty)) (.node 34 [(5, (-1))] (.node 33 [(4, (-1))] .empty .empty) (.node 35 [] .empty .empty)))))
theorem std_cut2v2_3_snf_trivial : TrivialSNFFactorizationCert 12 36 6 std_cut2v2_3_M std_cut2v2_3_P std_cut2v2_3_Lp std_cut2v2_3_Q std_cut2v2_3_Rq where
  validM := by rfl
  validP := by rfl
  validLp := by rfl
  validQ := by rfl
  validRq := by rfl
  factorization := by rfl
  left_inv_P := by rfl
  right_inv_Q := by rfl

def tw_m1_M : SparseMat := (.node 3 [(16, 1), (21, (-1)), (26, (-1)), (51, 1), (58, 1), (59, 2), (68, (-1)), (69, (-2))] (.node 1 [(4, (-2)), (8, (-1)), (24, 2), (30, 1), (40, (-1)), (45, 1), (48, 1), (55, (-1))] (.node 0 [(16, 2), (20, 1), (26, (-2)), (50, (-1))] .empty .empty) (.node 2 [(2, 2), (12, (-2)), (18, (-1)), (38, 1)] .empty .empty)) (.node 5 [(44, 1), (45, 2), (54, (-1)), (55, (-2))] (.node 4 [(2, 1), (12, (-1)), (19, 1), (39, (-1)), (46, (-1)), (47, (-2)), (66, 1), (67, 2)] .empty .empty) .empty))
def tw_m1_R : SparseMat := (.node 36 [] (.node 18 [(2, (-1)), (4, 2)] (.node 9 [] (.node 4 [] (.node 2 [(4, 1)] (.node 1 [] (.node 0 [] .empty .empty) .empty) (.node 3 [] .empty .empty)) (.node 7 [] (.node 6 [] (.node 5 [] .empty .empty) .empty) (.node 8 [(1, (-1))] .empty .empty))) (.node 14 [] (.node 12 [] (.node 11 [] (.node 10 [] .empty .empty) .empty) (.node 13 [] .empty .empty)) (.node 16 [] (.node 15 [] .empty .empty) (.node 17 [] .empty .empty)))) (.node 27 [] (.node 23 [] (.node 21 [] (.node 20 [] (.node 19 [] .empty .empty) .empty) (.node 22 [] .empty .empty)) (.node 25 [] (.node 24 [] .empty .empty) (.node 26 [] .empty .empty))) (.node 32 [] (.node 30 [] (.node 29 [] (.node 28 [] .empty .empty) .empty) (.node 31 [] .empty .empty)) (.node 34 [] (.node 33 [] .empty .empty) (.node 35 [] .empty .empty))))) (.node 54 [] (.node 45 [] (.node 41 [] (.node 39 [] (.node 38 [] (.node 37 [] .empty .empty) .empty) (.node 40 [] .empty .empty)) (.node 43 [] (.node 42 [] .empty .empty) (.node 44 [(5, 1)] .empty .empty))) (.node 50 [(0, (-1))] (.node 48 [] (.node 47 [] (.node 46 [] .empty .empty) .empty) (.node 49 [] .empty .empty)) (.node 52 [] (.node 51 [] .empty .empty) (.node 53 [] .empty .empty)))) (.node 63 [] (.node 59 [] (.node 57 [] (.node 56 [] (.node 55 [] .empty .empty) .empty) (.node 58 [] .empty .empty)) (.node 61 [] (.node 60 [] .empty .empty) (.node 62 [] .empty .empty))) (.node 68 [(3, (-1))] (.node 66 [] (.node 65 [] (.node 64 [] .empty .empty) .empty) (.node 67 [] .empty .empty)) (.node 70 [] (.node 69 [] .empty .empty) (.node 71 [] .empty .empty))))))
theorem tw_m1_snf_trivial : TrivialSNFRightInvCert 6 72 tw_m1_M tw_m1_R where
  validM := by rfl
  validR := by rfl
  right_inv := by rfl

def tw_m2_M : SparseMat := (.node 3 [(16, (-1)), (21, 1), (26, 1), (51, (-1)), (58, (-1)), (59, (-2)), (68, 1), (69, 2)] (.node 1 [(4, 2), (8, 1), (24, (-2)), (30, (-1)), (40, 1), (45, (-1)), (48, (-1)), (55, 1)] (.node 0 [(16, (-2)), (20, (-1)), (26, 2), (50, 1)] .empty .empty) (.node 2 [(2, (-2)), (12, 2), (18, 1), (38, (-1))] .empty .empty)) (.node 5 [(44, (-1)), (45, (-2)), (54, 1), (55, 2)] (.node 4 [(2, (-1)), (12, 1), (19, (-1)), (39, 1), (46, 1), (47, 2), (66, (-1)), (67, (-2))] .empty .empty) .empty))
def tw_m2_R : SparseMat := (.node 36 [] (.node 18 [(2, 1), (4, (-2))] (.node 9 [] (.node 4 [] (.node 2 [(4, (-1))] (.node 1 [] (.node 0 [] .empty .empty) .empty) (.node 3 [] .empty .empty)) (.node 7 [] (.node 6 [] (.node 5 [] .empty .empty) .empty) (.node 8 [(1, 1)] .empty .empty))) (.node 14 [] (.node 12 [] (.node 11 [] (.node 10 [] .empty .empty) .empty) (.node 13 [] .empty .empty)) (.node 16 [] (.node 15 [] .empty .empty) (.node 17 [] .empty .empty)))) (.node 27 [] (.node 23 [] (.node 21 [] (.node 20 [] (.node 19 [] .empty .empty) .empty) (.node 22 [] .empty .empty)) (.node 25 [] (.node 24 [] .empty .empty) (.node 26 [] .empty .empty))) (.node 32 [] (.node 30 [] (.node 29 [] (.node 28 [] .empty .empty) .empty) (.node 31 [] .empty .empty)) (.node 34 [] (.node 33 [] .empty .empty) (.node 35 [] .empty .empty))))) (.node 54 [] (.node 45 [] (.node 41 [] (.node 39 [] (.node 38 [] (.node 37 [] .empty .empty) .empty) (.node 40 [] .empty .empty)) (.node 43 [] (.node 42 [] .empty .empty) (.node 44 [(5, (-1))] .empty .empty))) (.node 50 [(0, 1)] (.node 48 [] (.node 47 [] (.node 46 [] .empty .empty) .empty) (.node 49 [] .empty .empty)) (.node 52 [] (.node 51 [] .empty .empty) (.node 53 [] .empty .empty)))) (.node 63 [] (.node 59 [] (.node 57 [] (.node 56 [] (.node 55 [] .empty .empty) .empty) (.node 58 [] .empty .empty)) (.node 61 [] (.node 60 [] .empty .empty) (.node 62 [] .empty .empty))) (.node 68 [(3, 1)] (.node 66 [] (.node 65 [] (.node 64 [] .empty .empty) .empty) (.node 67 [] .empty .empty)) (.node 70 [] (.node 69 [] .empty .empty) (.node 71 [] .empty .empty))))))
theorem tw_m2_snf_trivial : TrivialSNFRightInvCert 6 72 tw_m2_M tw_m2_R where
  validM := by rfl
  validR := by rfl
  right_inv := by rfl

def tw_m3_M : SparseMat := (.node 3 [(16, 1), (21, (-1)), (26, (-1)), (51, 1), (58, 1), (59, 2), (68, (-1)), (69, (-2))] (.node 1 [(4, (-2)), (8, (-1)), (24, 2), (30, 1), (40, (-1)), (45, 1), (48, 1), (55, (-1))] (.node 0 [(16, 2), (20, 1), (26, (-2)), (50, (-1))] .empty .empty) (.node 2 [(2, 2), (12, (-2)), (18, (-1)), (38, 1)] .empty .empty)) (.node 5 [(44, 1), (45, 2), (54, (-1)), (55, (-2))] (.node 4 [(2, 1), (12, (-1)), (19, 1), (39, (-1)), (46, (-1)), (47, (-2)), (66, 1), (67, 2)] .empty .empty) .empty))
def tw_m3_R : SparseMat := (.node 36 [] (.node 18 [(2, (-1)), (4, 2)] (.node 9 [] (.node 4 [] (.node 2 [(4, 1)] (.node 1 [] (.node 0 [] .empty .empty) .empty) (.node 3 [] .empty .empty)) (.node 7 [] (.node 6 [] (.node 5 [] .empty .empty) .empty) (.node 8 [(1, (-1))] .empty .empty))) (.node 14 [] (.node 12 [] (.node 11 [] (.node 10 [] .empty .empty) .empty) (.node 13 [] .empty .empty)) (.node 16 [] (.node 15 [] .empty .empty) (.node 17 [] .empty .empty)))) (.node 27 [] (.node 23 [] (.node 21 [] (.node 20 [] (.node 19 [] .empty .empty) .empty) (.node 22 [] .empty .empty)) (.node 25 [] (.node 24 [] .empty .empty) (.node 26 [] .empty .empty))) (.node 32 [] (.node 30 [] (.node 29 [] (.node 28 [] .empty .empty) .empty) (.node 31 [] .empty .empty)) (.node 34 [] (.node 33 [] .empty .empty) (.node 35 [] .empty .empty))))) (.node 54 [] (.node 45 [] (.node 41 [] (.node 39 [] (.node 38 [] (.node 37 [] .empty .empty) .empty) (.node 40 [] .empty .empty)) (.node 43 [] (.node 42 [] .empty .empty) (.node 44 [(5, 1)] .empty .empty))) (.node 50 [(0, (-1))] (.node 48 [] (.node 47 [] (.node 46 [] .empty .empty) .empty) (.node 49 [] .empty .empty)) (.node 52 [] (.node 51 [] .empty .empty) (.node 53 [] .empty .empty)))) (.node 63 [] (.node 59 [] (.node 57 [] (.node 56 [] (.node 55 [] .empty .empty) .empty) (.node 58 [] .empty .empty)) (.node 61 [] (.node 60 [] .empty .empty) (.node 62 [] .empty .empty))) (.node 68 [(3, (-1))] (.node 66 [] (.node 65 [] (.node 64 [] .empty .empty) .empty) (.node 67 [] .empty .empty)) (.node 70 [] (.node 69 [] .empty .empty) (.node 71 [] .empty .empty))))))
theorem tw_m3_snf_trivial : TrivialSNFRightInvCert 6 72 tw_m3_M tw_m3_R where
  validM := by rfl
  validR := by rfl
  right_inv := by rfl

def tw_m4_M : SparseMat := (.node 1 [(58, 1), (63, (-1)), (118, (-1)), (133, 1), (137, 2), (142, (-2)), (153, 1), (163, (-1)), (167, (-2)), (177, 2), (202, 2), (207, (-2))] (.node 0 [(8, 2), (10, 1), (13, (-2)), (25, (-1)), (38, (-2)), (40, (-1)), (48, 2), (51, 1), (56, (-1)), (60, 1), (73, 2), (78, (-2)), (81, (-1)), (91, 1), (116, 1), (121, (-1)), (137, 1), (142, (-1)), (145, 1), (150, (-1)), (167, (-1)), (177, 1), (202, 1), (207, (-1))] .empty .empty) .empty)
def tw_m4_R : SparseMat := (.node 108 [] (.node 54 [] (.node 27 [] (.node 13 [] (.node 6 [] (.node 3 [] (.node 1 [] (.node 0 [] .empty .empty) (.node 2 [] .empty .empty)) (.node 5 [] (.node 4 [] .empty .empty) .empty)) (.node 10 [] (.node 8 [] (.node 7 [] .empty .empty) (.node 9 [] .empty .empty)) (.node 12 [] (.node 11 [] .empty .empty) .empty))) (.node 20 [] (.node 17 [] (.node 15 [] (.node 14 [] .empty .empty) (.node 16 [] .empty .empty)) (.node 19 [] (.node 18 [] .empty .empty) .empty)) (.node 24 [] (.node 22 [] (.node 21 [] .empty .empty) (.node 23 [] .empty .empty)) (.node 26 [] (.node 25 [] .empty .empty) .empty)))) (.node 41 [] (.node 34 [] (.node 31 [] (.node 29 [] (.node 28 [] .empty .empty) (.node 30 [] .empty .empty)) (.node 33 [] (.node 32 [] .empty .empty) .empty)) (.node 38 [] (.node 36 [] (.node 35 [] .empty .empty) (.node 37 [] .empty .empty)) (.node 40 [] (.node 39 [] .empty .empty) .empty))) (.node 48 [] (.node 45 [] (.node 43 [] (.node 42 [] .empty .empty) (.node 44 [] .empty .empty)) (.node 47 [] (.node 46 [] .empty .empty) .empty)) (.node 51 [] (.node 50 [] (.node 49 [] .empty .empty) .empty) (.node 53 [] (.node 52 [] .empty .empty) .empty))))) (.node 81 [] (.node 68 [] (.node 61 [] (.node 58 [] (.node 56 [] (.node 55 [] .empty .empty) (.node 57 [] .empty .empty)) (.node 60 [] (.node 59 [] .empty .empty) .empty)) (.node 65 [] (.node 63 [] (.node 62 [] .empty .empty) (.node 64 [] .empty .empty)) (.node 67 [] (.node 66 [] .empty .empty) .empty))) (.node 75 [] (.node 72 [] (.node 70 [] (.node 69 [] .empty .empty) (.node 71 [] .empty .empty)) (.node 74 [] (.node 73 [] .empty .empty) .empty)) (.node 78 [] (.node 77 [] (.node 76 [] .empty .empty) .empty) (.node 80 [] (.node 79 [] .empty .empty) .empty)))) (.node 95 [] (.node 88 [] (.node 85 [] (.node 83 [] (.node 82 [] .empty .empty) (.node 84 [] .empty .empty)) (.node 87 [] (.node 86 [] .empty .empty) .empty)) (.node 92 [] (.node 90 [] (.node 89 [] .empty .empty) (.node 91 [] .empty .empty)) (.node 94 [] (.node 93 [] .empty .empty) .empty))) (.node 102 [] (.node 99 [] (.node 97 [] (.node 96 [] .empty .empty) (.node 98 [] .empty .empty)) (.node 101 [] (.node 100 [] .empty .empty) .empty)) (.node 105 [] (.node 104 [] (.node 103 [] .empty .empty) .empty) (.node 107 [] (.node 106 [] .empty .empty) .empty)))))) (.node 162 [] (.node 135 [] (.node 122 [] (.node 115 [] (.node 112 [] (.node 110 [] (.node 109 [] .empty .empty) (.node 111 [] .empty .empty)) (.node 114 [] (.node 113 [] .empty .empty) .empty)) (.node 119 [] (.node 117 [] (.node 116 [] .empty .empty) (.node 118 [] .empty .empty)) (.node 121 [] (.node 120 [] .empty .empty) .empty))) (.node 129 [] (.node 126 [] (.node 124 [] (.node 123 [] .empty .empty) (.node 125 [] .empty .empty)) (.node 128 [] (.node 127 [] .empty .empty) .empty)) (.node 132 [] (.node 131 [] (.node 130 [] .empty .empty) .empty) (.node 134 [] (.node 133 [] .empty .empty) .empty)))) (.node 149 [] (.node 142 [] (.node 139 [] (.node 137 [] (.node 136 [] .empty .empty) (.node 138 [] .empty .empty)) (.node 141 [] (.node 140 [] .empty .empty) .empty)) (.node 146 [] (.node 144 [] (.node 143 [] .empty .empty) (.node 145 [] .empty .empty)) (.node 148 [] (.node 147 [] .empty .empty) .empty))) (.node 156 [] (.node 153 [] (.node 151 [] (.node 150 [] .empty .empty) (.node 152 [] .empty .empty)) (.node 155 [] (.node 154 [] .empty .empty) .empty)) (.node 159 [] (.node 158 [] (.node 157 [] .empty .empty) .empty) (.node 161 [] (.node 160 [] .empty .empty) .empty))))) (.node 189 [] (.node 176 [] (.node 169 [] (.node 166 [] (.node 164 [] (.node 163 [(0, 2), (1, (-1))] .empty .empty) (.node 165 [] .empty .empty)) (.node 168 [] (.node 167 [] .empty .empty) .empty)) (.node 173 [] (.node 171 [] (.node 170 [] .empty .empty) (.node 172 [] .empty .empty)) (.node 175 [] (.node 174 [] .empty .empty) .empty))) (.node 183 [] (.node 180 [] (.node 178 [] (.node 177 [] .empty .empty) (.node 179 [] .empty .empty)) (.node 182 [] (.node 181 [] .empty .empty) .empty)) (.node 186 [] (.node 185 [] (.node 184 [] .empty .empty) .empty) (.node 188 [] (.node 187 [] .empty .empty) .empty)))) (.node 203 [] (.node 196 [] (.node 193 [] (.node 191 [] (.node 190 [] .empty .empty) (.node 192 [] .empty .empty)) (.node 195 [] (.node 194 [] .empty .empty) .empty)) (.node 200 [] (.node 198 [] (.node 197 [] .empty .empty) (.node 199 [] .empty .empty)) (.node 202 [] (.node 201 [] .empty .empty) .empty))) (.node 210 [] (.node 207 [(0, (-1))] (.node 205 [] (.node 204 [] .empty .empty) (.node 206 [] .empty .empty)) (.node 209 [] (.node 208 [] .empty .empty) .empty)) (.node 213 [] (.node 212 [] (.node 211 [] .empty .empty) .empty) (.node 215 [] (.node 214 [] .empty .empty) .empty)))))))
theorem tw_m4_snf_trivial : TrivialSNFRightInvCert 2 216 tw_m4_M tw_m4_R where
  validM := by rfl
  validR := by rfl
  right_inv := by rfl

def tw_cut2v2_1_M : SparseMat := (.node 18 [] (.node 9 [(4, (-1)), (9, 1)] (.node 4 [(2, (-1))] (.node 2 [(2, (-2))] (.node 1 [(4, 2), (8, 1)] (.node 0 [] .empty .empty) .empty) (.node 3 [] .empty .empty)) (.node 7 [] (.node 6 [(4, (-2)), (8, (-1))] (.node 5 [] .empty .empty) .empty) (.node 8 [(0, 2), (6, 1)] .empty .empty))) (.node 14 [] (.node 12 [(2, 2)] (.node 11 [] (.node 10 [(0, 1), (7, (-1))] .empty .empty) .empty) (.node 13 [(0, (-2)), (6, (-1))] .empty .empty)) (.node 16 [] (.node 15 [(2, 1)] .empty .empty) (.node 17 [] .empty .empty)))) (.node 27 [(3, (-1)), (10, (-1)), (11, (-2))] (.node 23 [(8, (-1)), (9, (-2))] (.node 21 [] (.node 20 [(2, (-1))] (.node 19 [(4, 1), (9, (-1))] .empty .empty) .empty) (.node 22 [(3, 1), (10, 1), (11, 2)] .empty .empty)) (.node 25 [(0, (-1)), (7, 1)] (.node 24 [(2, 1)] .empty .empty) (.node 26 [] .empty .empty))) (.node 32 [] (.node 30 [] (.node 29 [(6, 1), (7, 2)] (.node 28 [] .empty .empty) .empty) (.node 31 [] .empty .empty)) (.node 34 [(6, (-1)), (7, (-2))] (.node 33 [(8, 1), (9, 2)] .empty .empty) (.node 35 [] .empty .empty)))))
def tw_cut2v2_1_P : SparseMat := (.node 18 [] (.node 9 [(3, (-1))] (.node 4 [(1, (-1))] (.node 2 [(1, (-2))] (.node 1 [(3, 2), (5, 1)] (.node 0 [] .empty .empty) .empty) (.node 3 [] .empty .empty)) (.node 7 [] (.node 6 [(3, (-2)), (5, (-1))] (.node 5 [] .empty .empty) .empty) (.node 8 [(0, 2), (4, 1)] .empty .empty))) (.node 14 [] (.node 12 [(1, 2)] (.node 11 [] (.node 10 [(0, 1)] .empty .empty) .empty) (.node 13 [(0, (-2)), (4, (-1))] .empty .empty)) (.node 16 [] (.node 15 [(1, 1)] .empty .empty) (.node 17 [] .empty .empty)))) (.node 27 [(2, (-1))] (.node 23 [(5, (-1))] (.node 21 [] (.node 20 [(1, (-1))] (.node 19 [(3, 1)] .empty .empty) .empty) (.node 22 [(2, 1)] .empty .empty)) (.node 25 [(0, (-1))] (.node 24 [(1, 1)] .empty .empty) (.node 26 [] .empty .empty))) (.node 32 [] (.node 30 [] (.node 29 [(4, 1)] (.node 28 [] .empty .empty) .empty) (.node 31 [] .empty .empty)) (.node 34 [(4, (-1))] (.node 33 [(5, 1)] .empty .empty) (.node 35 [] .empty .empty)))))
def tw_cut2v2_1_Lp : SparseMat := (.node 3 [(9, (-1))] (.node 1 [(24, 1)] (.node 0 [(25, (-1))] .empty .empty) (.node 2 [(27, (-1))] .empty .empty)) (.node 5 [(33, 1)] (.node 4 [(34, (-1))] .empty .empty) .empty))
def tw_cut2v2_1_Q : SparseMat := (.node 3 [(4, 1), (9, (-1))] (.node 1 [(2, 1)] (.node 0 [(0, 1), (7, (-1))] .empty .empty) (.node 2 [(3, 1), (10, 1), (11, 2)] .empty .empty)) (.node 5 [(8, 1), (9, 2)] (.node 4 [(6, 1), (7, 2)] .empty .empty) .empty))
def tw_cut2v2_1_Rq : SparseMat := (.node 6 [(4, 1)] (.node 3 [(2, 1)] (.node 1 [] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(1, 1)] .empty .empty)) (.node 5 [] (.node 4 [(3, 1)] .empty .empty) .empty)) (.node 9 [] (.node 8 [(5, 1)] (.node 7 [] .empty .empty) .empty) (.node 11 [] (.node 10 [] .empty .empty) .empty)))
theorem tw_cut2v2_1_snf_trivial : TrivialSNFFactorizationCert 36 12 6 tw_cut2v2_1_M tw_cut2v2_1_P tw_cut2v2_1_Lp tw_cut2v2_1_Q tw_cut2v2_1_Rq where
  validM := by rfl
  validP := by rfl
  validLp := by rfl
  validQ := by rfl
  validRq := by rfl
  factorization := by rfl
  left_inv_P := by rfl
  right_inv_Q := by rfl

def tw_cut2v2_2_M : SparseMat := (.node 18 [] (.node 9 [(4, 1), (9, (-1))] (.node 4 [(2, 1)] (.node 2 [(2, 2)] (.node 1 [(4, (-2)), (8, (-1))] (.node 0 [] .empty .empty) .empty) (.node 3 [] .empty .empty)) (.node 7 [] (.node 6 [(4, 2), (8, 1)] (.node 5 [] .empty .empty) .empty) (.node 8 [(0, (-2)), (6, (-1))] .empty .empty))) (.node 14 [] (.node 12 [(2, (-2))] (.node 11 [] (.node 10 [(0, (-1)), (7, 1)] .empty .empty) .empty) (.node 13 [(0, 2), (6, 1)] .empty .empty)) (.node 16 [] (.node 15 [(2, (-1))] .empty .empty) (.node 17 [] .empty .empty)))) (.node 27 [(3, 1), (10, 1), (11, 2)] (.node 23 [(8, 1), (9, 2)] (.node 21 [] (.node 20 [(2, 1)] (.node 19 [(4, (-1)), (9, 1)] .empty .empty) .empty) (.node 22 [(3, (-1)), (10, (-1)), (11, (-2))] .empty .empty)) (.node 25 [(0, 1), (7, (-1))] (.node 24 [(2, (-1))] .empty .empty) (.node 26 [] .empty .empty))) (.node 32 [] (.node 30 [] (.node 29 [(6, (-1)), (7, (-2))] (.node 28 [] .empty .empty) .empty) (.node 31 [] .empty .empty)) (.node 34 [(6, 1), (7, 2)] (.node 33 [(8, (-1)), (9, (-2))] .empty .empty) (.node 35 [] .empty .empty)))))
def tw_cut2v2_2_P : SparseMat := (.node 18 [] (.node 9 [(3, 1)] (.node 4 [(1, 1)] (.node 2 [(1, 2)] (.node 1 [(3, (-2)), (5, (-1))] (.node 0 [] .empty .empty) .empty) (.node 3 [] .empty .empty)) (.node 7 [] (.node 6 [(3, 2), (5, 1)] (.node 5 [] .empty .empty) .empty) (.node 8 [(0, (-2)), (4, (-1))] .empty .empty))) (.node 14 [] (.node 12 [(1, (-2))] (.node 11 [] (.node 10 [(0, (-1))] .empty .empty) .empty) (.node 13 [(0, 2), (4, 1)] .empty .empty)) (.node 16 [] (.node 15 [(1, (-1))] .empty .empty) (.node 17 [] .empty .empty)))) (.node 27 [(2, 1)] (.node 23 [(5, 1)] (.node 21 [] (.node 20 [(1, 1)] (.node 19 [(3, (-1))] .empty .empty) .empty) (.node 22 [(2, (-1))] .empty .empty)) (.node 25 [(0, 1)] (.node 24 [(1, (-1))] .empty .empty) (.node 26 [] .empty .empty))) (.node 32 [] (.node 30 [] (.node 29 [(4, (-1))] (.node 28 [] .empty .empty) .empty) (.node 31 [] .empty .empty)) (.node 34 [(4, 1)] (.node 33 [(5, (-1))] .empty .empty) (.node 35 [] .empty .empty)))))
def tw_cut2v2_2_Lp : SparseMat := (.node 3 [(9, 1)] (.node 1 [(24, (-1))] (.node 0 [(25, 1)] .empty .empty) (.node 2 [(27, 1)] .empty .empty)) (.node 5 [(33, (-1))] (.node 4 [(34, 1)] .empty .empty) .empty))
def tw_cut2v2_2_Q : SparseMat := (.node 3 [(4, 1), (9, (-1))] (.node 1 [(2, 1)] (.node 0 [(0, 1), (7, (-1))] .empty .empty) (.node 2 [(3, 1), (10, 1), (11, 2)] .empty .empty)) (.node 5 [(8, 1), (9, 2)] (.node 4 [(6, 1), (7, 2)] .empty .empty) .empty))
def tw_cut2v2_2_Rq : SparseMat := (.node 6 [(4, 1)] (.node 3 [(2, 1)] (.node 1 [] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(1, 1)] .empty .empty)) (.node 5 [] (.node 4 [(3, 1)] .empty .empty) .empty)) (.node 9 [] (.node 8 [(5, 1)] (.node 7 [] .empty .empty) .empty) (.node 11 [] (.node 10 [] .empty .empty) .empty)))
theorem tw_cut2v2_2_snf_trivial : TrivialSNFFactorizationCert 36 12 6 tw_cut2v2_2_M tw_cut2v2_2_P tw_cut2v2_2_Lp tw_cut2v2_2_Q tw_cut2v2_2_Rq where
  validM := by rfl
  validP := by rfl
  validLp := by rfl
  validQ := by rfl
  validRq := by rfl
  factorization := by rfl
  left_inv_P := by rfl
  right_inv_Q := by rfl

def tw_cut2v2_3_M : SparseMat := (.node 6 [(8, 1), (13, (-1)), (29, 1), (34, (-1))] (.node 3 [(22, 1), (27, (-1))] (.node 1 [] (.node 0 [(8, 2), (10, 1), (13, (-2)), (25, (-1))] .empty .empty) (.node 2 [(2, (-2)), (4, (-1)), (12, 2), (15, 1), (20, (-1)), (24, 1)] .empty .empty)) (.node 5 [] (.node 4 [(1, 2), (6, (-2)), (9, (-1)), (19, 1)] .empty .empty) .empty)) (.node 9 [(9, 1), (19, (-1)), (23, (-2)), (33, 2)] (.node 8 [(1, 1), (6, (-1)), (23, (-1)), (33, 1)] (.node 7 [(10, (-1)), (25, 1), (29, 2), (34, (-2))] .empty .empty) .empty) (.node 11 [(22, 2), (27, (-2))] (.node 10 [(22, 1), (27, (-1))] .empty .empty) .empty)))
def tw_cut2v2_3_P : SparseMat := (.node 6 [(2, 1)] (.node 3 [(5, 1)] (.node 1 [] (.node 0 [(2, 2), (4, 1)] .empty .empty) (.node 2 [(1, (-1))] .empty .empty)) (.node 5 [] (.node 4 [(0, 2), (3, (-1))] .empty .empty) .empty)) (.node 9 [(3, 1)] (.node 8 [(0, 1)] (.node 7 [(4, (-1))] .empty .empty) .empty) (.node 11 [(5, 2)] (.node 10 [(5, 1)] .empty .empty) .empty)))
def tw_cut2v2_3_Lp : SparseMat := (.node 3 [(4, (-1)), (8, 2)] (.node 1 [(2, (-1))] (.node 0 [(8, 1)] .empty .empty) (.node 2 [(6, 1)] .empty .empty)) (.node 5 [(3, 1)] (.node 4 [(7, (-1))] .empty .empty) .empty))
def tw_cut2v2_3_Q : SparseMat := (.node 3 [(9, 1), (19, (-1)), (23, (-2)), (33, 2)] (.node 1 [(2, 2), (4, 1), (12, (-2)), (15, (-1)), (20, 1), (24, (-1))] (.node 0 [(1, 1), (6, (-1)), (23, (-1)), (33, 1)] .empty .empty) (.node 2 [(8, 1), (13, (-1)), (29, 1), (34, (-1))] .empty .empty)) (.node 5 [(22, 1), (27, (-1))] (.node 4 [(10, 1), (25, (-1)), (29, (-2)), (34, 2)] .empty .empty) .empty))
def tw_cut2v2_3_Rq : SparseMat := (.node 18 [] (.node 9 [(3, 1)] (.node 4 [] (.node 2 [] (.node 1 [(0, 1)] (.node 0 [] .empty .empty) .empty) (.node 3 [] .empty .empty)) (.node 7 [] (.node 6 [] (.node 5 [] .empty .empty) .empty) (.node 8 [] .empty .empty))) (.node 14 [] (.node 12 [] (.node 11 [] (.node 10 [] .empty .empty) .empty) (.node 13 [] .empty .empty)) (.node 16 [] (.node 15 [] .empty .empty) (.node 17 [] .empty .empty)))) (.node 27 [(5, (-1))] (.node 23 [] (.node 21 [] (.node 20 [] (.node 19 [] .empty .empty) .empty) (.node 22 [] .empty .empty)) (.node 25 [(2, (-2)), (4, (-1))] (.node 24 [(1, (-1))] .empty .empty) (.node 26 [] .empty .empty))) (.node 32 [] (.node 30 [] (.node 29 [] (.node 28 [] .empty .empty) .empty) (.node 31 [] .empty .empty)) (.node 34 [(2, (-1))] (.node 33 [] .empty .empty) (.node 35 [] .empty .empty)))))
theorem tw_cut2v2_3_snf_trivial : TrivialSNFFactorizationCert 12 36 6 tw_cut2v2_3_M tw_cut2v2_3_P tw_cut2v2_3_Lp tw_cut2v2_3_Q tw_cut2v2_3_Rq where
  validM := by rfl
  validP := by rfl
  validLp := by rfl
  validQ := by rfl
  validRq := by rfl
  factorization := by rfl
  left_inv_P := by rfl
  right_inv_Q := by rfl

def sep_std_S0 : SparseMat := (.node 3 [] (.node 1 [(2, (-1)), (12, 1)] (.node 0 [(8, 1), (13, (-1))] .empty .empty) (.node 2 [(1, 1), (6, (-1))] .empty .empty)) (.node 5 [] (.node 4 [] .empty .empty) .empty))
def sep_std_S1 : SparseMat := (.node 3 [(29, 1), (34, (-1))] (.node 1 [] (.node 0 [] .empty .empty) (.node 2 [] .empty .empty)) (.node 5 [(22, 1), (27, (-1))] (.node 4 [(23, (-1)), (33, 1)] .empty .empty) .empty))
def sep_std_C0 : SparseMat := (.node 3 [] (.node 1 [] (.node 0 [] .empty .empty) (.node 2 [] .empty .empty)) (.node 5 [] (.node 4 [] .empty .empty) .empty))
def sep_std_C0_sub : SparseMat := .empty
def sep_std_C0_subInv : SparseMat := .empty
def sep_std_C0_K : SparseMat := (.node 3 [(3, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(5, 1)] (.node 4 [(4, 1)] .empty .empty) .empty))
def sep_std_C0_Ksub : SparseMat := (.node 3 [(3, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(5, 1)] (.node 4 [(4, 1)] .empty .empty) .empty))
def sep_std_C0_KsubInv : SparseMat := (.node 3 [(3, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(5, 1)] (.node 4 [(4, 1)] .empty .empty) .empty))
theorem sep_std_C0_comb : isComb2Mod 2 0 0 6 sep_std_S0 sep_std_S1 sep_std_C0 = true := by rfl
theorem sep_std_C0_rank : ModPRankCert 2 6 36 0 sep_std_C0 sep_std_C0_sub sep_std_C0_subInv sep_std_C0_K sep_std_C0_Ksub sep_std_C0_KsubInv [] [] [0, 1, 2, 3, 4, 5] where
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
def sep_std_C1 : SparseMat := (.node 3 [] (.node 1 [(2, 1), (12, 1)] (.node 0 [(8, 1), (13, 1)] .empty .empty) (.node 2 [(1, 1), (6, 1)] .empty .empty)) (.node 5 [] (.node 4 [] .empty .empty) .empty))
def sep_std_C1_sub : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty))
def sep_std_C1_subInv : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty))
def sep_std_C1_K : SparseMat := (.node 1 [(4, 1)] (.node 0 [(3, 1)] .empty .empty) (.node 2 [(5, 1)] .empty .empty))
def sep_std_C1_Ksub : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty))
def sep_std_C1_KsubInv : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty))
theorem sep_std_C1_comb : isComb2Mod 2 1 0 6 sep_std_S0 sep_std_S1 sep_std_C1 = true := by rfl
theorem sep_std_C1_rank : ModPRankCert 2 6 36 3 sep_std_C1 sep_std_C1_sub sep_std_C1_subInv sep_std_C1_K sep_std_C1_Ksub sep_std_C1_KsubInv [2, 1, 0] [1, 2, 8] [3, 4, 5] where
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
def sep_std_C2 : SparseMat := (.node 3 [(29, 1), (34, 1)] (.node 1 [] (.node 0 [] .empty .empty) (.node 2 [] .empty .empty)) (.node 5 [(22, 1), (27, 1)] (.node 4 [(23, 1), (33, 1)] .empty .empty) .empty))
def sep_std_C2_sub : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty))
def sep_std_C2_subInv : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty))
def sep_std_C2_K : SparseMat := (.node 1 [(1, 1)] (.node 0 [(2, 1)] .empty .empty) (.node 2 [(0, 1)] .empty .empty))
def sep_std_C2_Ksub : SparseMat := (.node 1 [(1, 1)] (.node 0 [(2, 1)] .empty .empty) (.node 2 [(0, 1)] .empty .empty))
def sep_std_C2_KsubInv : SparseMat := (.node 1 [(1, 1)] (.node 0 [(2, 1)] .empty .empty) (.node 2 [(0, 1)] .empty .empty))
theorem sep_std_C2_comb : isComb2Mod 2 0 1 6 sep_std_S0 sep_std_S1 sep_std_C2 = true := by rfl
theorem sep_std_C2_rank : ModPRankCert 2 6 36 3 sep_std_C2 sep_std_C2_sub sep_std_C2_subInv sep_std_C2_K sep_std_C2_Ksub sep_std_C2_KsubInv [5, 4, 3] [22, 23, 29] [0, 1, 2] where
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
def sep_std_C3 : SparseMat := (.node 3 [(29, 1), (34, 1)] (.node 1 [(2, 1), (12, 1)] (.node 0 [(8, 1), (13, 1)] .empty .empty) (.node 2 [(1, 1), (6, 1)] .empty .empty)) (.node 5 [(22, 1), (27, 1)] (.node 4 [(23, 1), (33, 1)] .empty .empty) .empty))
def sep_std_C3_sub : SparseMat := (.node 3 [(3, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(5, 1)] (.node 4 [(4, 1)] .empty .empty) .empty))
def sep_std_C3_subInv : SparseMat := (.node 3 [(3, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(5, 1)] (.node 4 [(4, 1)] .empty .empty) .empty))
def sep_std_C3_K : SparseMat := .empty
def sep_std_C3_Ksub : SparseMat := .empty
def sep_std_C3_KsubInv : SparseMat := .empty
theorem sep_std_C3_comb : isComb2Mod 2 1 1 6 sep_std_S0 sep_std_S1 sep_std_C3 = true := by rfl
theorem sep_std_C3_rank : ModPRankCert 2 6 36 6 sep_std_C3 sep_std_C3_sub sep_std_C3_subInv sep_std_C3_K sep_std_C3_Ksub sep_std_C3_KsubInv [2, 1, 0, 5, 4, 3] [1, 2, 8, 22, 23, 29] [] where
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
def sep_tw_S0 : SparseMat := (.node 3 [(8, 1), (13, (-1)), (29, 1), (34, (-1))] (.node 1 [(2, (-2)), (4, (-1)), (12, 2), (15, 1), (20, (-1)), (24, 1)] (.node 0 [(8, 2), (10, 1), (13, (-2)), (25, (-1))] .empty .empty) (.node 2 [(1, 2), (6, (-2)), (9, (-1)), (19, 1)] .empty .empty)) (.node 5 [(22, 1), (27, (-1))] (.node 4 [(1, 1), (6, (-1)), (23, (-1)), (33, 1)] .empty .empty) .empty))
def sep_tw_S1 : SparseMat := (.node 3 [(10, (-1)), (25, 1), (29, 2), (34, (-2))] (.node 1 [(22, 1), (27, (-1))] (.node 0 [] .empty .empty) (.node 2 [] .empty .empty)) (.node 5 [(22, 2), (27, (-2))] (.node 4 [(9, 1), (19, (-1)), (23, (-2)), (33, 2)] .empty .empty) .empty))
def sep_tw_C0 : SparseMat := (.node 3 [] (.node 1 [] (.node 0 [] .empty .empty) (.node 2 [] .empty .empty)) (.node 5 [] (.node 4 [] .empty .empty) .empty))
def sep_tw_C0_sub : SparseMat := .empty
def sep_tw_C0_subInv : SparseMat := .empty
def sep_tw_C0_K : SparseMat := (.node 3 [(3, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(5, 1)] (.node 4 [(4, 1)] .empty .empty) .empty))
def sep_tw_C0_Ksub : SparseMat := (.node 3 [(3, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(5, 1)] (.node 4 [(4, 1)] .empty .empty) .empty))
def sep_tw_C0_KsubInv : SparseMat := (.node 3 [(3, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(5, 1)] (.node 4 [(4, 1)] .empty .empty) .empty))
theorem sep_tw_C0_comb : isComb2Mod 2 0 0 6 sep_tw_S0 sep_tw_S1 sep_tw_C0 = true := by rfl
theorem sep_tw_C0_rank : ModPRankCert 2 6 36 0 sep_tw_C0 sep_tw_C0_sub sep_tw_C0_subInv sep_tw_C0_K sep_tw_C0_Ksub sep_tw_C0_KsubInv [] [] [0, 1, 2, 3, 4, 5] where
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
def sep_tw_C1 : SparseMat := (.node 3 [(8, 1), (13, 1), (29, 1), (34, 1)] (.node 1 [(4, 1), (15, 1), (20, 1), (24, 1)] (.node 0 [(10, 1), (25, 1)] .empty .empty) (.node 2 [(9, 1), (19, 1)] .empty .empty)) (.node 5 [(22, 1), (27, 1)] (.node 4 [(1, 1), (6, 1), (23, 1), (33, 1)] .empty .empty) .empty))
def sep_tw_C1_sub : SparseMat := (.node 3 [(3, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(5, 1)] (.node 4 [(4, 1)] .empty .empty) .empty))
def sep_tw_C1_subInv : SparseMat := (.node 3 [(3, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty)) (.node 5 [(5, 1)] (.node 4 [(4, 1)] .empty .empty) .empty))
def sep_tw_C1_K : SparseMat := .empty
def sep_tw_C1_Ksub : SparseMat := .empty
def sep_tw_C1_KsubInv : SparseMat := .empty
theorem sep_tw_C1_comb : isComb2Mod 2 1 0 6 sep_tw_S0 sep_tw_S1 sep_tw_C1 = true := by rfl
theorem sep_tw_C1_rank : ModPRankCert 2 6 36 6 sep_tw_C1 sep_tw_C1_sub sep_tw_C1_subInv sep_tw_C1_K sep_tw_C1_Ksub sep_tw_C1_KsubInv [4, 1, 3, 2, 0, 5] [1, 4, 8, 9, 10, 22] [] where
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
def sep_tw_C2 : SparseMat := (.node 3 [(10, 1), (25, 1)] (.node 1 [(22, 1), (27, 1)] (.node 0 [] .empty .empty) (.node 2 [] .empty .empty)) (.node 5 [] (.node 4 [(9, 1), (19, 1)] .empty .empty) .empty))
def sep_tw_C2_sub : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty))
def sep_tw_C2_subInv : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty))
def sep_tw_C2_K : SparseMat := (.node 1 [(0, 1)] (.node 0 [(2, 1)] .empty .empty) (.node 2 [(5, 1)] .empty .empty))
def sep_tw_C2_Ksub : SparseMat := (.node 1 [(0, 1)] (.node 0 [(1, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty))
def sep_tw_C2_KsubInv : SparseMat := (.node 1 [(0, 1)] (.node 0 [(1, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty))
theorem sep_tw_C2_comb : isComb2Mod 2 0 1 6 sep_tw_S0 sep_tw_S1 sep_tw_C2 = true := by rfl
theorem sep_tw_C2_rank : ModPRankCert 2 6 36 3 sep_tw_C2 sep_tw_C2_sub sep_tw_C2_subInv sep_tw_C2_K sep_tw_C2_Ksub sep_tw_C2_KsubInv [4, 3, 1] [9, 10, 22] [0, 2, 5] where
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
def sep_tw_C3 : SparseMat := (.node 3 [(8, 1), (10, 1), (13, 1), (25, 1), (29, 1), (34, 1)] (.node 1 [(4, 1), (15, 1), (20, 1), (22, 1), (24, 1), (27, 1)] (.node 0 [(10, 1), (25, 1)] .empty .empty) (.node 2 [(9, 1), (19, 1)] .empty .empty)) (.node 5 [(22, 1), (27, 1)] (.node 4 [(1, 1), (6, 1), (9, 1), (19, 1), (23, 1), (33, 1)] .empty .empty) .empty))
def sep_tw_C3_sub : SparseMat := (.node 3 [(3, 1)] (.node 1 [(1, 1), (5, 1)] (.node 0 [(0, 1), (3, 1)] .empty .empty) (.node 2 [(2, 1), (4, 1)] .empty .empty)) (.node 5 [(5, 1)] (.node 4 [(4, 1)] .empty .empty) .empty))
def sep_tw_C3_subInv : SparseMat := (.node 3 [(3, 1)] (.node 1 [(1, 1), (5, 1)] (.node 0 [(0, 1), (3, 1)] .empty .empty) (.node 2 [(2, 1), (4, 1)] .empty .empty)) (.node 5 [(5, 1)] (.node 4 [(4, 1)] .empty .empty) .empty))
def sep_tw_C3_K : SparseMat := .empty
def sep_tw_C3_Ksub : SparseMat := .empty
def sep_tw_C3_KsubInv : SparseMat := .empty
theorem sep_tw_C3_comb : isComb2Mod 2 1 1 6 sep_tw_S0 sep_tw_S1 sep_tw_C3 = true := by rfl
theorem sep_tw_C3_rank : ModPRankCert 2 6 36 6 sep_tw_C3 sep_tw_C3_sub sep_tw_C3_subInv sep_tw_C3_K sep_tw_C3_Ksub sep_tw_C3_KsubInv [4, 1, 3, 2, 0, 5] [1, 4, 8, 9, 10, 22] [] where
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
  | ⟨3, _⟩ => 6
def sep_twRank : Fin 4 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 6
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 6
theorem sep_rank_count_ne :
    (fin4Coords.filter (fun a => sep_stdRank a == 6)).length ≠
    (fin4Coords.filter (fun b => sep_twRank b == 6)).length := by decide
theorem sep_no_mod2_rank_preserving_equiv
    (f g : Fin 4 → Fin 4)
    (h_fg : ∀ b, b ∈ fin4Coords → f (g b) = b)
    (h_gf : ∀ a, a ∈ fin4Coords → g (f a) = a)
    (h_rank : ∀ a, a ∈ fin4Coords → sep_twRank (f a) = sep_stdRank a) : False := by
  exact not_rank_preserving_bijection_of_count_ne fin4Coords fin4Coords
    sep_stdRank sep_twRank 6 sep_rank_count_ne f g
    (fun a _ => mem_fin4Coords (f a))
    (fun b _ => mem_fin4Coords (g b))
    h_fg h_gf (by decide) (by decide) h_rank


end NilplieCert.TwoK3Cert
