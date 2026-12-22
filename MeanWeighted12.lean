import Paper.Sections.SpatialRate
open MeasureTheory Set Filter Metric
noncomputable section
namespace Glass.New12

/-- Integrating by parts against a smooth spatial cutoff retains the full
L¹ commutator instead of replacing it by a global quadratic bound. -/
theorem weighted_residual {L M A S : ℝ} {B : ℝ → State →L[ℝ] ℝ} {R : Profile}
    {ψ : ℝ → ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hac : AbsolutelyContinuousOnInterval B 0 L)
    (hr : AbsolutelyContinuousOnInterval R 0 L)
    (hp : ContDiff ℝ 1 ψ) (hs : tsupport ψ ⊆ Ioo 0 L)
    (hw : ∀ x, ψ x ∈ Icc (0:ℝ) 1) (hd : ∀ x, ‖deriv ψ x‖ ≤ A)
    (hb : ∀ᵐ x ∂dx L, ‖B x‖ ≤ M ∧ ‖deriv B x‖ ≤ M*S)
    (hi : Integrable R (dx L)) :
    -(∫ x, ψ x * B x (deriv R x) ∂dx L) ≤ (A*M+M*S)*(∫ x, ‖R x‖ ∂dx L) := by
  obtain ⟨_,hi',eq⟩ := ac_space_weighted hL hac hr hp hs
  rw [eq,neg_neg,← integral_const_mul]
  refine integral_mono_ae hi' (hi.norm.const_mul _) ?_
  filter_upwards [hb] with x hx
  have h₁ : deriv ψ x * B x (R x) ≤ A*M*‖R x‖ := by
    apply (le_abs_self _).trans
    rw [abs_mul,← Real.norm_eq_abs (deriv ψ x),← Real.norm_eq_abs (B x (R x)),mul_assoc]
    exact mul_le_mul (hd x) (((B x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hx.1 (norm_nonneg _))) (norm_nonneg _) hA
  have h₂ : ψ x * deriv B x (R x) ≤ M*S*‖R x‖ := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_of_nonneg (hw x).1,← Real.norm_eq_abs (deriv B x (R x))]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hw x).2).trans
    exact ((deriv B x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _))
  nlinarith only [h₁,h₂]

end Glass.New12
