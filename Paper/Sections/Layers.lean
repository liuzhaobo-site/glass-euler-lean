import Paper.Sections.FrontIntegral

/-! Superposition of straight fronts ordered by a scalar parameter. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace Glass

def layer (a s : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y in Ioo (0:ℝ) 1, front (s y) (a y) t x

variable {a s : ℝ → ℝ} {L T : ℝ}

theorem layer_front_measurable (ha : Continuous a) (hs : Continuous s) :
    Measurable (fun p : ℝ × (ℝ × ℝ) => front (s p.1) (a p.1) p.2.1 p.2.2) := by
  have hm : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.2.2 < a p.1 + s p.1*p.2.1} :=
    measurableSet_lt (measurable_snd.comp measurable_snd)
      ((ha.measurable.comp measurable_fst).add
        ((hs.measurable.comp measurable_fst).mul (measurable_fst.comp measurable_snd)))
  exact Measurable.ite hm measurable_const measurable_const

theorem layer_measurable (ha : Continuous a) (hs : Continuous s) :
    Measurable (fun z : ℝ × ℝ => layer a s z.1 z.2) :=
  ((layer_front_measurable ha hs).stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ioo (0:ℝ) 1))).measurable

private theorem front_parameter_integrable (ha : Continuous a) (hs : Continuous s)
    (t x : ℝ) {D : ℝ → ℝ} (hd : ContinuousOn D (Icc 0 1)) :
    IntegrableOn (fun y => front (s y) (a y) t x * D y) (Ioo 0 1) := by
  have hm : Measurable (fun y => front (s y) (a y) t x) :=
    (layer_front_measurable ha hs).comp (measurable_id.prodMk
      (show Measurable (fun _ : ℝ => (t,x)) from measurable_const))
  exact (hd.integrableOn_Icc.mono_set Ioo_subset_Icc_self).bdd_mul hm.aestronglyMeasurable
    (Eventually.of_forall fun y => front_norm_le _ _ _ _)

theorem layer_mem (ha : Continuous a) (hs : Continuous s) (t x : ℝ) :
    layer a s t x ∈ Icc (0:ℝ) 1 := by
  have hi : IntegrableOn (fun y => front (s y) (a y) t x) (Ioo 0 1) := by
    simpa only [mul_one] using
      front_parameter_integrable ha hs t x (continuousOn_const (c := (1:ℝ)))
  constructor
  · exact integral_nonneg fun y => by unfold front; split <;> simp
  · refine (integral_mono hi (integrable_const (1:ℝ)) ?_).trans_eq ?_
    · intro y
      exact (le_abs_self _).trans (front_norm_le (s y) (a y) t x)
    · simp [measureReal_def, Real.volume_Ioo]

/-- Every vertical section of the ordered family is an initial interval
of labels, with the possible endpoints 0 and 1 included in the choice of β. -/
private theorem layer_cut (ha : Continuous a) (hs : Continuous s) {t : ℝ}
    (hm : StrictAntiOn (fun y => a y + s y*t) (Icc 0 1)) (x : ℝ) :
    ∃ β ∈ Icc (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, (x < a y + s y*t ↔ y < β) := by
  let F := fun y => a y + s y*t
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  by_cases hl : x < F 1
  · refine ⟨1,h₁,fun y hy => iff_of_true ?_ hy.2⟩
    exact hl.trans (hm (Ioo_subset_Icc_self hy) h₁ hy.2)
  by_cases hr : F 0 < x
  · refine ⟨0,h₀,fun y hy => iff_of_false ?_ (not_lt.mpr hy.1.le)⟩
    exact not_lt.mpr ((hm h₀ (Ioo_subset_Icc_self hy) hy.1).trans hr).le
  have hc : Continuous F := ha.add (hs.mul continuous_const)
  obtain ⟨β,hβ,he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show x ∈ Icc (F 1) (F 0) from ⟨le_of_not_gt hl,le_of_not_gt hr⟩)
  refine ⟨β,hβ,fun y hy => ?_⟩
  rw [← he]
  exact hm.lt_iff_gt hβ (Ioo_subset_Icc_self hy)

theorem layer_interval (ha : Continuous a) (hs : Continuous s) {t : ℝ}
    (hm : StrictAntiOn (fun y => a y + s y*t) (Icc 0 1)) (x : ℝ) (D : ℝ → ℝ) :
    (∫ y in Ioo (0:ℝ) 1, front (s y) (a y) t x * D y) =
      ∫ y in Ioo (0:ℝ) (layer a s t x), D y := by
  obtain ⟨β,hβ,hc⟩ := layer_cut ha hs hm x
  have he (G : ℝ → ℝ) : (∫ y in Ioo (0:ℝ) 1, front (s y) (a y) t x * G y) =
      ∫ y in Ioo (0:ℝ) β, G y := by
    have hi : Ioo 0 β ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo le_rfl hβ.2
    calc
      _ = ∫ y in Ioo (0:ℝ) 1, (Ioo 0 β).indicator G y := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro y hy
        by_cases h : y < β
        · simp only [front,ite_eq_left ((hc y hy).mpr h),one_mul,
            indicator_of_mem (show y ∈ Ioo 0 β from ⟨hy.1,h⟩)]
        · simp only [front,ite_eq_right (mt (hc y hy).mp h),zero_mul,
            indicator_of_notMem (show y ∉ Ioo 0 β from fun h' => h h'.2)]
      _ = _ := by rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hi]
  have hb : layer a s t x = β := by
    simpa only [layer,mul_one,setIntegral_const,measureReal_def,Real.volume_Ioo,
      sub_zero,ENNReal.toReal_ofReal hβ.1,smul_eq_mul] using he (fun _ => 1)
  rw [hb,he]

theorem layer_comp (ha : Continuous a) (hs : Continuous s) {t : ℝ}
    (hm : StrictAntiOn (fun y => a y + s y*t) (Icc 0 1)) (x : ℝ)
    {E D : ℝ → ℝ} (he : ∀ y ∈ Icc (0:ℝ) 1, HasDerivAt E (D y) y)
    (hd : ContinuousOn D (Icc 0 1)) :
    E (layer a s t x) = E 0 + ∫ y in Ioo (0:ℝ) 1, front (s y) (a y) t x * D y := by
  have hβ := layer_mem ha hs t x
  have hi : uIcc 0 (layer a s t x) ⊆ Icc 0 1 := by
    rw [uIcc_of_le hβ.1]
    exact Icc_subset_Icc le_rfl hβ.2
  rw [layer_interval ha hs hm, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hβ.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => he y (hi hy))
      ((hd.mono hi).intervalIntegrable)]
  ring

private theorem layer_constant (hL : 0 < L) (hT : 0 < T) {φ : Test}
    (hφ : IsTest L T φ) (E Q : ℝ) :
    IntegrableOn (fun z => E * fderiv ℝ φ z (1,0) + Q * fderiv ℝ φ z (0,1)) (strip L T) ∧
    (∫ z in strip L T, E * fderiv ℝ φ z (1,0) + Q * fderiv ℝ φ z (0,1)) = 0 := by
  have hz (x : ℝ) : φ (0,x) = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl (0:ℝ)) (hφ.2.2 h).1.1)
  have hm : volume.restrict (strip L T) = volume.restrict (Ico 0 T ×ˢ Ioo 0 L) := by
    rw [strip, Measure.volume_eq_prod, ← Measure.prod_restrict, restrict_Ioo_eq_restrict_Ico,
      Measure.prod_restrict]
  unfold IntegrableOn
  rw [hm]
  simpa only [IntegrableOn,hz,mul_zero,integral_zero,neg_zero] using
    constant_tail (T := 0) hL hT.le hφ E Q

/-- Weak equation for a continuum of ordered fronts. Only the actual
parameter interval needs differentiability and continuous derivatives. -/
theorem layer_weak_deriv (hL : 0 < L) (hT : 0 < T) (ha : Continuous a) (hs : Continuous s)
    (hanti : ∀ t ∈ Icc 0 T, StrictAntiOn (fun y => a y + s y*t) (Icc 0 1))
    {E Q D R : ℝ → ℝ} (he : ∀ y ∈ Icc (0:ℝ) 1, HasDerivAt E (D y) y)
    (hq : ∀ y ∈ Icc (0:ℝ) 1, HasDerivAt Q (R y) y)
    (hd : ContinuousOn D (Icc 0 1)) (hr : ContinuousOn R (Icc 0 1))
    (hrel : ∀ y ∈ Icc (0:ℝ) 1, R y = s y * D y) {φ : Test} (hφ : IsTest L T φ) :
    (∫ z in strip L T, E (layer a s z.1 z.2) * fderiv ℝ φ z (1,0) +
      Q (layer a s z.1 z.2) * fderiv ℝ φ z (0,1)) = 0 := by
  have : IsFiniteMeasure (volume.restrict (strip L T)) := by
    rw [Measure.volume_eq_prod,strip,← Measure.prod_restrict]
    infer_instance
  let F := fun (y : ℝ) (z : ℝ × ℝ) => front (s y) (a y) z.1 z.2 *
    (D y * fderiv ℝ φ z (1,0) + R y * fderiv ℝ φ z (0,1))
  have hi (v : ℝ × ℝ) : IntegrableOn (fun z => fderiv ℝ φ z v) (strip L T) :=
    (((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ v)).integrableOn
  have hF : Integrable (Function.uncurry F)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (strip L T))) := by
    have h₁ := ((hd.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self).mul_prod (hi (1,0))
    have h₂ := ((hr.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self).mul_prod (hi (0,1))
    exact (h₁.add h₂).bdd_mul (layer_front_measurable ha hs).aestronglyMeasurable
      (Eventually.of_forall fun p => front_norm_le _ _ _ _)
  have hzero : (∫ z in strip L T, ∫ y in Ioo (0:ℝ) 1, F y z) = 0 := by
    rw [← integral_integral_swap (f := F) hF]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    change (∫ z in strip L T, F y z) = 0
    unfold F
    rw [front_integral hL hT hφ, hrel y (Ioo_subset_Icc_self hy),sub_self,zero_mul]
  obtain ⟨hconst,hc⟩ := layer_constant hL hT hφ (E 0) (Q 0)
  have hinner : IntegrableOn (fun z => ∫ y in Ioo (0:ℝ) 1, F y z) (strip L T) :=
    hF.integral_prod_right
  calc
    _ = ∫ z in strip L T, (E 0 * fderiv ℝ φ z (1,0) + Q 0 * fderiv ℝ φ z (0,1)) +
        ∫ y in Ioo (0:ℝ) 1, F y z := by
      apply setIntegral_congr_fun (show MeasurableSet (strip L T) from
        measurableSet_Ioo.prod measurableSet_Ioo)
      intro z hz
      have hm := hanti z.1 (Ioo_subset_Icc_self hz.1)
      have h₁ := (front_parameter_integrable ha hs z.1 z.2 hd).mul_const (fderiv ℝ φ z (1,0))
      have h₂ := (front_parameter_integrable ha hs z.1 z.2 hr).mul_const (fderiv ℝ φ z (0,1))
      have hi' : (∫ y in Ioo (0:ℝ) 1, F y z) =
          (∫ y in Ioo (0:ℝ) 1, front (s y) (a y) z.1 z.2 * D y) * fderiv ℝ φ z (1,0) +
          (∫ y in Ioo (0:ℝ) 1, front (s y) (a y) z.1 z.2 * R y) * fderiv ℝ φ z (0,1) := by
        rw [← integral_mul_const,← integral_mul_const,← integral_add h₁ h₂]
        apply integral_congr_ae
        filter_upwards with y
        unfold F
        ring
      dsimp only
      rw [layer_comp ha hs hm z.2 he hd, layer_comp ha hs hm z.2 hq hr,hi']
      ring
    _ = 0 := by rw [integral_add hconst hinner,hc,hzero,add_zero]

theorem layer_weak {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {a s : ℝ → ℝ}
    (ha : Continuous a) (hs : Continuous s)
    (hanti : ∀ t ∈ Icc 0 T, StrictAntiOn (fun y => a y + s y*t) (Icc 0 1))
    {E Q : ℝ → ℝ} (he : ContDiff ℝ 1 E) (hq : ContDiff ℝ 1 Q)
    (hrel : ∀ y ∈ Icc (0:ℝ) 1, deriv Q y = s y * deriv E y)
    {φ : Test} (hφ : IsTest L T φ) :
    (∫ z in strip L T, E (layer a s z.1 z.2) * fderiv ℝ φ z (1,0) +
      Q (layer a s z.1 z.2) * fderiv ℝ φ z (0,1)) = 0 :=
  layer_weak_deriv hL hT ha hs hanti (fun y _ => (he.differentiable one_ne_zero y).hasDerivAt)
    (fun y _ => (hq.differentiable one_ne_zero y).hasDerivAt) he.continuous_deriv_one.continuousOn
    hq.continuous_deriv_one.continuousOn hrel hφ

end Glass
