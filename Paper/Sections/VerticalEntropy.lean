import Paper.Sections.TestSlice
import Paper.Sections.ChainSpace

/-! §9.3. From a vertical one-sided differential inequality to the weak
entropy test with an explicit L¹ error. The positive part of the entropy
derivative is all that needs a space-time majorant. -/
open Set MeasureTheory Filter
open scoped ContDiff
namespace Glass
variable {L T B : ℝ} {φ : Test}

theorem vertical_parts (hT : 0 ≤ T) (hp : IsTest L T φ) (x : ℝ)
    {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 T) :
    Integrable (fun t => deriv f t * φ (t,x)) (dx T) ∧
    (∫ t, f t * fderiv ℝ φ (t,x) (1,0) ∂dx T) =
      -(∫ t, deriv f t * φ (t,x) ∂dx T) := by
  let θ := fun t => φ (t,x)
  have hc : ContDiff ℝ 1 θ := (hp.1.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have ha : AbsolutelyContinuousOnInterval θ 0 T := hc.contDiffOn.absolutelyContinuousOnInterval
  have h₀ : θ 0 = 0 := image_eq_zero_of_notMem_tsupport (f := φ)
    (fun h => lt_irrefl _ (hp.2.2 h).1.1)
  have h₁ : θ T = 0 := image_eq_zero_of_notMem_tsupport (f := φ)
    (fun h => lt_irrefl _ (hp.2.2 h).1.2)
  have hd (t) : deriv θ t = fderiv ℝ φ (t,x) (1,0) :=
    ((hp.1.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).deriv
  have he := hf.integral_mul_deriv_eq_deriv_mul ha
  rw [h₀,h₁,mul_zero,mul_zero,sub_zero,zero_sub,
      intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at he
  simp_rw [hd] at he
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
    (hf.intervalIntegrable_deriv.mul_continuousOn ha.continuousOn),he⟩

theorem vertical_entropy {γ : ℝ} {U : Path} {R : Test}
    (hT : 0 ≤ T) (hp : IsTest L T φ) (hn : ∀ z, 0 ≤ φ z) (hb : ∀ z, φ z ≤ B)
    (hi : IntegrableOn (fun z => entropy γ (U z.1 z.2)) (strip L T))
    (hr : IntegrableOn R (strip L T))
    (ha : ∀ᵐ x ∂dx L, AbsolutelyContinuousOnInterval (fun t => entropy γ (U t x)) 0 T)
    (hd : ∀ᵐ x ∂dx L, ∀ᵐ t ∂dx T,
      deriv (fun s => entropy γ (U s x)) t ≤ R (t,x) ∧ 0 ≤ R (t,x)) :
    -(B*(∫ z in strip L T, R z)) ≤ weak L T U (entropy γ) (fun _ => 0) φ := by
  have hc : Continuous (fun z => fderiv ℝ φ z (1,0)) :=
    (hp.1.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := 0) (b := T)).prod
    (isCompact_Icc (a := 0) (b := L))).exists_bound_of_continuousOn hc.continuousOn
  have hμ : volume.restrict (strip L T) = (dx T).prod (dx L) := by
    rw [Measure.volume_eq_prod,strip,dx,dx,← Measure.prod_restrict]
  have hj : Integrable (fun z => entropy γ (U z.1 z.2) * fderiv ℝ φ z (1,0))
      ((dx T).prod (dx L)) := by
    rw [← hμ]
    apply Integrable.mul_bdd hi hc.aestronglyMeasurable (c := C)
    filter_upwards [ae_restrict_mem (show MeasurableSet (strip L T) from
      measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    exact hC _ ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx T) := by unfold dx; infer_instance
  rw [IntegrableOn,hμ] at hr
  simp only [weak,zero_mul,add_zero,hμ]
  rw [integral_prod_symm _ hr,integral_prod_symm _ hj,← integral_const_mul,← integral_neg]
  apply integral_mono_ae (hr.integral_prod_right.const_mul B).neg hj.integral_prod_right
  filter_upwards [ha,hd,hr.prod_left_ae] with x hx hd' hr'
  obtain ⟨hint,he⟩ := vertical_parts hT hp x hx
  rw [he,Pi.neg_apply,neg_le_neg_iff,← integral_const_mul]
  refine integral_mono_ae hint (hr'.const_mul _) ?_
  filter_upwards [hd'] with t ht
  exact (mul_le_mul_of_nonneg_right ht.1 (hn _)).trans
    ((mul_le_mul_of_nonneg_left (hb _) ht.2).trans_eq (mul_comm _ _))

end Glass
