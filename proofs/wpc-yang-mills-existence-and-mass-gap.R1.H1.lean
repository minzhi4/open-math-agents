import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1

-- Credit: @minzhi4

private theorem one_by_one_commute (X Y : Matrix (Fin 1) (Fin 1) ℂ) : X * Y = Y * X := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1.H1 := by
  intro h g hg
  have hdim : 1 ≤ g.n := by
    by_contra h
    have hn : g.n = 0 := by omega
    obtain ⟨X, _, Y, _, hXY⟩ := hg.1
    have hcomm : ∀ X Y : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ, X * Y = Y * X := by
      rw [hn]
      exact one_by_one_commute
    exact hXY (sub_eq_zero.mpr (hcomm X Y))
  obtain ⟨C, hC, order, ho, T, hT, hcurv, hstress, k, m, hgap, hcut⟩ := h g hdim hg
  exact ⟨C, hC, order, ho, T, hT, hcurv, hstress, 1 / ((k : ℝ) + 1), (m : ℝ) + 1,
    by positivity, by positivity, hgap, hcut⟩
