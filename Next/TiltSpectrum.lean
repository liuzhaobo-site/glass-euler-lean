import Next.GammaLoss
import Paper.Sections.Characteristics

/-! §6.2. The Jacobian of the conserved variable in tilted time has
trivial kernel when the outgoing sound speed exceeds the shock speed. -/
namespace Glass

theorem gammaFlux_deriv {γ : ℝ} {u : State} (hu : Physical γ u) (b : ℝ) (w : State) :
    fderiv ℝ (gammaFlux γ b) u w = w + (1/chi γ b) • fderiv ℝ (flux γ) u w := by
  have h : fderiv ℝ (gammaFlux γ b) u =
      ContinuousLinearMap.id ℝ State + (1/chi γ b) • fderiv ℝ (flux γ) u :=
    ((hasFDerivAt_id u).add ((flux_diff hu).hasFDerivAt.const_smul (1/chi γ b))).fderiv
  rw [h]
  rfl

theorem gammaFlux_injective {γ b : ℝ} (hg : 1 < γ) {u : State} (hu : Physical γ u)
    (hc : chi γ b < Real.sqrt (γ * pressure γ u / u 0)) :
    Function.Injective (fderiv ℝ (gammaFlux γ b) u) := by
  intro x y hxy
  have h : fderiv ℝ (gammaFlux γ b) u (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  rw [gammaFlux_deriv hu] at h
  have hχ := chi_pos hg b
  have he := congrArg (fun z : State => chi γ b • z) (eq_neg_of_add_eq_zero_right h)
  rw [smul_smul,one_div,mul_inv_cancel₀ hχ.ne',one_smul,smul_neg,← neg_smul] at he
  by_contra hne
  have hs := (characteristic_speeds hg hu (-chi γ b)).mp ⟨x-y,sub_ne_zero.mpr hne,he⟩
  rcases hs with hs | hs | hs <;> linarith only [hc,hχ,hs]

end Glass
