import Paper.Sections.Moment

/-! Testing entropy production against a product of smooth bump functions. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Glass

private theorem tensor_deriv {ψ θ : ℝ → ℝ} (hp : ContDiff ℝ ∞ ψ)
    (ht : ContDiff ℝ ∞ θ) (z : ℝ × ℝ) :
    fderiv ℝ (fun w : ℝ × ℝ => θ w.1 * ψ w.2) z (1,0) = ψ z.2 * deriv θ z.1 := by
  have h₁ := (ht.differentiable (by simp) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h₂ := (hp.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
  have h := (h₁.mul h₂).fderiv
  change fderiv ℝ ((θ ∘ Prod.fst) * (ψ ∘ Prod.snd)) z (1,0) = _
  rw [h]
  simp

private theorem tensor_integrable {γ L T : ℝ} {U : Path} (hg : 1 < γ)
    (hu : Admissible γ L T U) (ψ χ : ℝ → ℝ) (hp : Continuous ψ) (ht : Continuous χ) :
    IntegrableOn (fun z => entropy γ (U z.1 z.2) * ψ z.2 * χ z.1)
      (strip L T) := by
  let f : ℝ × ℝ → ℝ := fun z => entropy γ (U z.1 z.2) * ψ z.2 * χ z.1
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  let ν := volume.restrict (Ioo (0 : ℝ) L)
  have hprod : volume.restrict (strip L T) = μ.prod ν := by
    rw [Measure.volume_eq_prod, strip, ← Measure.prod_restrict]
  have hm : AEStronglyMeasurable f (μ.prod ν) := by
    rw [← hprod]
    exact (((entropy_measurable γ).comp_aemeasurable hu.1.aemeasurable).mul
      (hp.measurable.comp measurable_snd).aemeasurable |>.mul
      (ht.measurable.comp measurable_fst).aemeasurable).aestronglyMeasurable
  obtain ⟨K, hK, hsub, hval⟩ := hu.2.1
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    ((entropy_smooth hg).continuousOn.mono hsub)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := L)).exists_bound_of_continuousOn
    hp.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    ht.continuousOn
  have hb : ∀ᵐ z ∂μ.prod ν, ‖hm.mk f z‖ ≤ A * B * C := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_le hm.stronglyMeasurable_mk.measurable.norm measurable_const)).mpr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := T)),
      Measure.ae_ae_of_ae_prod hm.ae_eq_mk] with t htv he
    have ht' := Ioo_subset_Icc_self htv
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := L)),
      he, hval t ht'] with x hx hx' hxK
    rw [← hx']
    change ‖entropy γ (U t x) * ψ x * χ t‖ ≤ _
    rw [norm_mul, norm_mul]
    have ha := hA _ hxK
    have hb' := hB _ (Ioo_subset_Icc_self hx)
    exact mul_le_mul (mul_le_mul ha hb' (norm_nonneg _) ((norm_nonneg _).trans ha))
      (hC t ht') (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans ha)
        ((norm_nonneg _).trans hb'))
  change Integrable f (volume.restrict (strip L T))
  rw [hprod]
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  refine (integrable_const (μ := μ.prod ν) (A * B * C)).mono' hm ?_
  filter_upwards [hb, hm.ae_eq_mk] with z hz he
  exact (congrArg norm he).trans_le hz

theorem tensor_test {γ L T : ℝ} {U : Path} (hg : 1 < γ)
    (hu : Admissible γ L T U) (_hcont : TimeContinuous L T U)
    (ψ θ : ℝ → ℝ) (hp : ContDiff ℝ ∞ ψ) (hpc : HasCompactSupport ψ)
    (hps : tsupport ψ ⊆ Ioo 0 L) (hpn : ∀ x, 0 ≤ ψ x)
    (ht : ContDiff ℝ ∞ θ) (htc : HasCompactSupport θ)
    (hts : tsupport θ ⊆ Ioo 0 T) (htn : ∀ t, 0 ≤ θ t) :
    (∫ t in Ioo (0 : ℝ) T, (∫ x, entropy γ (U t x) * ψ x ∂dx L) * deriv θ t) ≤ 0 := by
  let φ : Test := fun z => θ z.1 * ψ z.2
  have hs : tsupport φ ⊆ tsupport θ ×ˢ tsupport ψ := by
    apply closure_minimal _ ((isClosed_tsupport θ).prod (isClosed_tsupport ψ))
    intro z hz
    exact ⟨subset_closure (show θ z.1 ≠ 0 from left_ne_zero_of_mul hz),
      subset_closure (show ψ z.2 ≠ 0 from right_ne_zero_of_mul hz)⟩
  have hφ : IsTest L T φ :=
    ⟨(ht.comp contDiff_fst).mul (hp.comp contDiff_snd),
      (htc.prod hpc).of_isClosed_subset (isClosed_tsupport _) hs,
      hs.trans (Set.prod_mono hts hps)⟩
  have h := entropy_distribution hg hu hφ (fun z => mul_nonneg (htn _) (hpn _))
  have hi := tensor_integrable hg hu ψ (deriv θ) hp.continuous (ht.continuous_deriv (by simp))
  simp only [φ, tensor_deriv hp ht, ← mul_assoc] at h
  rw [Measure.volume_eq_prod, strip] at h hi
  rw [setIntegral_prod _ hi] at h
  simpa only [dx, integral_mul_const] using h

end Glass
