import OMAStatements.S_oeis_a055186

namespace OMA.P055186

open OMA.S_oeis_a055186

lemma iter_prefix (m j : ℕ) : step^[m] [0] <+: step^[m + j] [0] := by
  induction j with
  | zero => exact List.prefix_refl _
  | succ j ih =>
    refine ih.trans ?_
    rw [show m + (j + 1) = (m + j) + 1 by omega, Function.iterate_succ_apply']
    exact List.prefix_append _ _

lemma getD_of_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma val20 : (step^[20] [0]).getD 697 0 = 53 := by
  decide +kernel

lemma a698 : a 698 = 53 := by
  have hp := iter_prefix 20 678
  have e : (step^[20] [0]).getD 697 0 = (step^[20 + 678] [0]).getD 697 0 :=
    getD_of_prefix hp (by decide +kernel)
  show (step^[698] [0]).getD 697 0 = 53
  exact e.symm.trans val20

end OMA.P055186

open OMA.S_oeis_a055186 OMA.P055186 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a055186.main) := by
  rintro ⟨h, -⟩
  have h1 := h 698 (by norm_num)
  rw [a698] at h1
  push_cast at h1
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 698 by norm_num), Real.sqrt_nonneg 698]
