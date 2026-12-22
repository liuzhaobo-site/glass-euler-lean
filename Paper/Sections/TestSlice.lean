import Paper.Sections.WaitConst

/-! Spatial tests on time slices of the open strip, §3.2. -/
open Set MeasureTheory Filter
open scoped ContDiff
namespace Glass

theorem test_slice {L T : ℝ} {φ : Test} (hp : IsTest L T φ) (t : ℝ) :
    ContDiff ℝ ∞ (fun x => φ (t,x)) ∧ HasCompactSupport (fun x => φ (t,x)) ∧
      tsupport (fun x => φ (t,x)) ⊆ Ioo 0 L ∧
      ∀ x, deriv (fun y => φ (t,y)) x = fderiv ℝ φ (t,x) (0,1) := by
  have hs : tsupport (fun x => φ (t,x)) ⊆ Ioo 0 L := by
    have h := tsupport_comp_subset_preimage (f := fun x => (t,x)) φ
      (continuous_const.prodMk continuous_id)
    exact fun _ hx => (hp.2.2 (h hx)).2
  refine ⟨hp.1.comp (contDiff_const.prodMk contDiff_id),
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs.trans Ioo_subset_Icc_self),
    hs,?_⟩
  intro x
  have hd : HasDerivAt (fun y => φ (t,y)) (fderiv ℝ φ (t,x) (0,1)) x :=
    (hp.1.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
  exact hd.deriv

theorem test_strip {L T D : ℝ} {φ : Test} {V : ℝ × ℝ → ℝ}
    (hp : IsTest L T φ) (hT : 0 < T) (hv : IntegrableOn V (strip L T))
    (h : ∀ t ∈ Ioo 0 T, |∫ x in Ioo 0 L, V (t,x) * deriv (fun y => φ (t,y)) x| ≤ D) :
    |∫ z in strip L T, V z * fderiv ℝ φ z (0,1)| ≤ D*T := by
  have hd : Continuous (fun z => fderiv ℝ φ z (0,1)) :=
    (hp.1.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := 0) (b := T)).prod
    (isCompact_Icc (a := 0) (b := L))).exists_bound_of_continuousOn hd.continuousOn
  have hi : IntegrableOn (fun z => V z * fderiv ℝ φ z (0,1)) (strip L T) := by
    apply Integrable.mul_bdd hv hd.aestronglyMeasurable (c := B)
    filter_upwards [ae_restrict_mem (show MeasurableSet (strip L T) from
      measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    exact hB _ ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  rw [Measure.volume_eq_prod,strip] at hi ⊢
  rw [setIntegral_prod _ hi, ← Real.norm_eq_abs]
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ _ in Ioo (0:ℝ) T, D := by
      apply setIntegral_mono_on hi.integral_prod_left.norm (integrable_const _) measurableSet_Ioo
      intro t ht
      simpa only [Real.norm_eq_abs,(test_slice hp t).2.2.2] using h t ht
    _ = D*T := by
      rw [setIntegral_const,measureReal_def,Real.volume_Ioo,sub_zero,
        ENNReal.toReal_ofReal hT.le,smul_eq_mul,mul_comm]

end Glass
