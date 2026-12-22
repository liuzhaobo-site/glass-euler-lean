import Paper.Sections.Variation

/-! Translating the full BV slice pays for the complement of any set of
exceptional windows. A small oscillation times total variation remains. -/
noncomputable section
open Set MeasureTheory Filter Metric
namespace Glass.JumpSign12
variable {L h ρ A : ℝ} {f : Profile}

theorem rate_remainder (hh : 0 < h) (hl : h < L) (hr : 0 < ρ) (hA : 0 ≤ A)
    (ht : tv L f ≤ ENNReal.ofReal ρ) {W : Set ℝ} (hm : MeasurableSet W)
    (hs : W ⊆ Ioo 0 (L-h)) {F : ℝ → ℝ} (hi : Integrable F (dx (L-h)))
    (ho : ∀ᵐ y ∂dx (L-h), y ∉ W → ‖F y‖ ≤ A * h⁻¹ * ‖f (y+h)-f y‖) :
    (∫ y in W, F y) - A*ρ ≤ ∫ y, F y ∂dx (L-h) := by
  let S := Ioo 0 (L-h)
  let G := fun y => A * h⁻¹ * ‖f (y+h)-f y‖
  have hfi : IntegrableOn F S := hi
  have hgi : IntegrableOn G S := (tv_difference_integrable hh.le ht).norm.const_mul _
  have hmon : ∀ᵐ y ∂volume.restrict (S \ W), ‖F y‖ ≤ G y := by
    have hsub : S \ W ⊆ S := sdiff_subset
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub ho,
      ae_restrict_mem (show MeasurableSet (S \ W) from measurableSet_Ioo.diff hm)]
      with y hy hy'
    exact hy hy'.2
  have hbound : ‖∫ y in S \ W, F y‖ ≤ A*ρ := by
    apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono_ae ((hfi.mono_set sdiff_subset).norm)
      (hgi.mono_set sdiff_subset) hmon).trans
    apply (setIntegral_mono_set hgi (Eventually.of_forall (fun y => by
      change 0 ≤ A * h⁻¹ * ‖f (y+h)-f y‖
      positivity)) (Eventually.of_forall fun y hy => hy.1)).trans
    unfold G S
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (tv_translation hh hl hr ht) (by positivity :
      0 ≤ A*h⁻¹)).trans_eq ?_
    rw [mul_assoc,inv_mul_cancel_left₀ hh.ne']
  rw [setIntegral_sdiff hm hfi hs,Real.norm_eq_abs] at hbound
  change _ ≤ ∫ y in S, F y
  linarith [(abs_le.mp hbound).1]

end Glass.JumpSign12
