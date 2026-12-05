import OMAStatements.S_oeis_a055187

open OMA.S_oeis_a055187 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a055187.main) := by
  rintro ⟨-, h, -⟩
  have h9 := (h 9 (by norm_num)).1
  rw [show a 9 = 3 by decide +kernel] at h9
  norm_num [show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)] at h9
