import Paper.Sections.VerticalEntropy

/-! §9.3. Distributional residual on the open strip from slice
derivatives. Absolute continuity rules out impulses at switching times. -/
open Set MeasureTheory Filter
open scoped ContDiff
namespace Glass
variable {L T : ℝ} {φ F G R S : Test}

def IsTestC1 (L T : ℝ) (φ : Test) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ strip L T

theorem IsTest.toC1 (hp : IsTest L T φ) : IsTestC1 L T φ :=
  ⟨hp.1.of_le (by simp),hp.2⟩

theorem line_parts (hL : 0 ≤ L) {θ f v : ℝ → ℝ}
    (hc : ContDiff ℝ 1 θ) (h₀ : θ 0 = 0) (h₁ : θ L = 0)
    (hd : ∀ x, deriv θ x = v x) (hf : AbsolutelyContinuousOnInterval f 0 L) :
    (∫ x, f x * v x ∂dx L) = -(∫ x, deriv f x * θ x ∂dx L) := by
  have ha : AbsolutelyContinuousOnInterval θ 0 L := hc.contDiffOn.absolutelyContinuousOnInterval
  have he := hf.integral_mul_deriv_eq_deriv_mul ha
  rw [h₀,h₁,mul_zero,mul_zero,sub_zero,zero_sub,
      intervalIntegral.integral_of_le hL,intervalIntegral.integral_of_le hL,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at he
  simp_rw [hd] at he
  exact he

theorem horizontal_parts (hL : 0 ≤ L) (hp : IsTestC1 L T φ) (t : ℝ)
    {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 L) :
    (∫ x, f x * fderiv ℝ φ (t,x) (0,1) ∂dx L) =
      -(∫ x, deriv f x * φ (t,x) ∂dx L) := by
  refine line_parts hL (θ := fun x => φ (t,x))
    (hp.1.comp (contDiff_const.prodMk contDiff_id)) ?_ ?_ ?_ hf
  · exact image_eq_zero_of_notMem_tsupport (f := φ) (fun h => lt_irrefl _ (hp.2.2 h).2.1)
  · exact image_eq_zero_of_notMem_tsupport (f := φ) (fun h => lt_irrefl _ (hp.2.2 h).2.2)
  · exact fun x => ((hp.1.differentiable one_ne_zero (t,x)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).deriv

theorem vertical_parts_c1 (hT : 0 ≤ T) (hp : IsTestC1 L T φ) (x : ℝ)
    {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 T) :
    (∫ t, f t * fderiv ℝ φ (t,x) (1,0) ∂dx T) =
      -(∫ t, deriv f t * φ (t,x) ∂dx T) := by
  refine line_parts hT (θ := fun t => φ (t,x))
    (hp.1.comp (contDiff_id.prodMk contDiff_const)) ?_ ?_ ?_ hf
  · exact image_eq_zero_of_notMem_tsupport (f := φ) (fun h => lt_irrefl _ (hp.2.2 h).1.1)
  · exact image_eq_zero_of_notMem_tsupport (f := φ) (fun h => lt_irrefl _ (hp.2.2 h).1.2)
  · exact fun t => ((hp.1.differentiable one_ne_zero (t,x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).deriv

theorem strip_mul_continuous (hf : IntegrableOn F (strip L T)) (hg : Continuous G) :
    IntegrableOn (fun z => F z * G z) (strip L T) := by
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := 0) (b := T)).prod
    (isCompact_Icc (a := 0) (b := L))).exists_bound_of_continuousOn hg.continuousOn
  apply Integrable.mul_bdd hf hg.aestronglyMeasurable (c := B)
  filter_upwards [ae_restrict_mem (show MeasurableSet (strip L T) from
    measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
  exact hB _ ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩

theorem strip_parts (hL : 0 ≤ L) (hT : 0 ≤ T) (hp : IsTestC1 L T φ)
    (hf : IntegrableOn F (strip L T)) (hg : IntegrableOn G (strip L T))
    (hr : IntegrableOn R (strip L T)) (hs : IntegrableOn S (strip L T))
    (ha : ∀ᵐ x ∂dx L, AbsolutelyContinuousOnInterval (fun t => F (t,x)) 0 T ∧
      ∀ᵐ t ∂dx T, deriv (fun u => F (u,x)) t = R (t,x))
    (hb : ∀ᵐ t ∂dx T, AbsolutelyContinuousOnInterval (fun x => G (t,x)) 0 L ∧
      ∀ᵐ x ∂dx L, deriv (fun y => G (t,y)) x = S (t,x)) :
    (∫ z in strip L T, F z * fderiv ℝ φ z (1,0) - G z * fderiv ℝ φ z (0,1)) =
      -(∫ z in strip L T, R z * φ z - S z * φ z) := by
  have h₁ := strip_mul_continuous hf
    ((hp.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := ((1,0) : ℝ × ℝ))))
  have h₂ := strip_mul_continuous hg
    ((hp.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := ((0,1) : ℝ × ℝ))))
  have h₃ := strip_mul_continuous hr hp.1.continuous
  have h₄ := strip_mul_continuous hs hp.1.continuous
  have hm : volume.restrict (strip L T) = (dx T).prod (dx L) := by
    rw [Measure.volume_eq_prod,strip,dx,dx,← Measure.prod_restrict]
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx T) := by unfold dx; infer_instance
  rw [integral_sub h₁ h₂,integral_sub h₃ h₄,hm,show ∀ a b : ℝ, -(a-b) = -a - -b by intros; ring]
  rw [IntegrableOn,hm] at h₁ h₂ h₃ h₄
  congr 1
  · rw [integral_prod_symm _ h₁,integral_prod_symm _ h₃,← integral_neg]
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [vertical_parts_c1 hT hp x hx.1]
    exact congrArg Neg.neg (integral_congr_ae (hx.2.mono fun t h => congrArg (· * φ (t,x)) h))
  · rw [integral_prod _ h₂,integral_prod _ h₄,← integral_neg]
    apply integral_congr_ae
    filter_upwards [hb] with t ht
    rw [horizontal_parts hL hp t ht.1]
    exact congrArg Neg.neg (integral_congr_ae (ht.2.mono fun x h => congrArg (· * φ (t,x)) h))

end Glass
