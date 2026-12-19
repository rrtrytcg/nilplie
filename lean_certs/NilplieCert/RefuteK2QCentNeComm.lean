import NilplieCert.Prelude

namespace NilplieCert.RefuteK2QCentNeComm
open NilplieCert

def qcent_M : SparseMat := (.node 1 [(5, 1)] (.node 0 [(0, 1), (4, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty))
def qcent_sub : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty))
def qcent_subInv : SparseMat := (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) (.node 2 [(2, 1)] .empty .empty))
def qcent_K : SparseMat := .empty
def qcent_Ksub : SparseMat := .empty
def qcent_KsubInv : SparseMat := .empty
theorem qcent_rank_cert : ModPRankCert 2 3 9 3 qcent_M qcent_sub qcent_subInv qcent_K qcent_Ksub qcent_KsubInv [0, 2, 1] [0, 2, 5] [] where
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

def comm_M : SparseMat := (.node 2 [(0, 1), (4, 1)] (.node 1 [(1, 1)] (.node 0 [(3, 1)] .empty .empty) .empty) (.node 4 [(2, 1)] (.node 3 [(5, 1)] .empty .empty) .empty))
def comm_sub : SparseMat := (.node 2 [(2, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty) (.node 4 [(4, 1)] (.node 3 [(3, 1)] .empty .empty) .empty))
def comm_subInv : SparseMat := (.node 2 [(2, 1)] (.node 1 [(1, 1)] (.node 0 [(0, 1)] .empty .empty) .empty) (.node 4 [(4, 1)] (.node 3 [(3, 1)] .empty .empty) .empty))
def comm_K : SparseMat := .empty
def comm_Ksub : SparseMat := .empty
def comm_KsubInv : SparseMat := .empty
theorem comm_rank_cert : ModPRankCert 2 5 9 5 comm_M comm_sub comm_subInv comm_K comm_Ksub comm_KsubInv [2, 1, 4, 0, 3] [0, 1, 2, 3, 5] [] where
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

theorem refutation_nullity_diff : ModPNullityDiffCert 2 3 9 3 5 9 5 qcent_M qcent_sub qcent_subInv qcent_K qcent_Ksub qcent_KsubInv [0, 2, 1] [0, 2, 5] [] comm_M comm_sub comm_subInv comm_K comm_Ksub comm_KsubInv [2, 1, 4, 0, 3] [0, 1, 2, 3, 5] [] where
  rank1 := qcent_rank_cert
  rank2 := comm_rank_cert
  nullity_ne := by decide

end NilplieCert.RefuteK2QCentNeComm
