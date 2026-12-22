import Next.TiltSpectrum

/-! §6.2. The eigenvalue transformation for the tilted conserved
variable, including the change of sign on the left acoustic branch. -/
namespace Glass

theorem tilt_eigen {γ b : ℝ} {u : State} (hu : Physical γ u) {w : State} {s : ℝ}
    (he : fderiv ℝ (flux γ) u w = s • w) (hs : 1 + s / chi γ b ≠ 0) :
    fderiv ℝ (flux γ) u w = (s / (1 + s / chi γ b)) • fderiv ℝ (gammaFlux γ b) u w := by
  have h : w + (1 / chi γ b) • s • w = (1 + s / chi γ b) • w := by
    rw [smul_smul, one_div, mul_comm _ s, ← div_eq_mul_inv, add_smul, one_smul]
  rw [gammaFlux_deriv hu, he, h, smul_smul, div_mul_cancel₀ _ hs]

theorem tilt_speed_denominators {γ b c : ℝ} (hχ : 0 < chi γ b) (hc : chi γ b < c) :
    1 + (-c) / chi γ b < 0 ∧ 0 < 1 + c / chi γ b := by
  have ht : 1 < c / chi γ b := (lt_div_iff₀ hχ).mpr (by rwa [one_mul])
  rw [neg_div]
  constructor <;> linarith only [ht]

theorem tilt_speed_order {γ b c : ℝ} (hχ : 0 < chi γ b) (hc : chi γ b < c) :
    0 / (1 + 0 / chi γ b) = 0 ∧ 0 < c / (1 + c / chi γ b) ∧
      c / (1 + c / chi γ b) < (-c) / (1 + (-c) / chi γ b) := by
  obtain ⟨hn,hp⟩ := tilt_speed_denominators hχ hc
  have h₀ := hχ.trans hc
  refine ⟨zero_div _,div_pos h₀ hp,?_⟩
  rw [lt_div_iff_of_neg hn, div_mul_eq_mul_div, lt_div_iff₀ hp, neg_div]
  linarith only [h₀]

end Glass
