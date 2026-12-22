import TestContent12
import Crop12

/-! The total variation of a scalar distributional derivative on
the strip. The open-set formula determines its values on all Borel
sets, and gives the bound for tests of either sign. -/
noncomputable section
open Filter Set MeasureTheory Glass.New12
open scoped ENNReal
namespace Glass.EntropyLocal12

def derivTest (L T : ℝ) (f : Test) (v : Plane) (φ : Test) : ℝ :=
  -(∫ z in strip L T, f z * fderiv ℝ φ z v)

def VariationMeasure (L T : ℝ) (f : Test) (v : Plane) (μ : Measure Plane) : Prop :=
  IsFiniteMeasure μ ∧ μ.Regular ∧
  ∀ s, IsOpen s → μ s = mass L T (derivTest L T f v) s

variable {L T a b R S : ℝ} {f φ : Test} {v : Plane} {μ ν : Measure Plane}

theorem derivTest_integrable (hf : IntegrableOn f (strip L T)) (hp : IsTest L T φ)
    (v : Plane) : IntegrableOn (fun z => f z * fderiv ℝ φ z v) (strip L T) := by
  have hd : Continuous (fun z => fderiv ℝ φ z v) :=
    (hp.1.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B,hB⟩ := (hp.2.1.fderiv_apply ℝ v).exists_bound_of_continuous hd
  exact hf.integrable.mul_bdd hd.aestronglyMeasurable (Eventually.of_forall hB)

theorem derivTest_add (hf : IntegrableOn f (strip L T)) (v : Plane) :
    TestAdd L T (derivTest L T f v) := by
  intro φ ψ hp hq
  unfold derivTest
  rw [← neg_add,← integral_add (derivTest_integrable hf hp v) (derivTest_integrable hf hq v)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [fderiv_add (hp.1.differentiable (by simp) z) (hq.1.differentiable (by simp) z),
    add_apply,mul_add]

theorem variation_exists (hf : IntegrableOn f (strip L T))
    {J : ℝ} (h : ∀ φ, IsTest L T φ → (∀ z, |φ z| ≤ 1) → derivTest L T f v φ ≤ J) :
    ∃ μ, VariationMeasure L T f v μ ∧ μ univ ≤ ENNReal.ofReal J := by
  have hm : mass L T (derivTest L T f v) univ ≤ ENNReal.ofReal J :=
    iSup_le fun φ => ENNReal.ofReal_le_ofReal (h _ φ.property.1 φ.property.2.2)
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm
  have ha := derivTest_add hf v
  exact ⟨(testContent ha hfin).measure,
    ⟨testContent_finite ha hfin,inferInstance,fun s hs => testContent_open ha hfin hs⟩,
    (testContent_open ha hfin isOpen_univ).trans_le hm⟩

theorem VariationMeasure.unique (h : VariationMeasure L T f v μ)
    (k : VariationMeasure L T f v ν) : μ = ν := by
  have : μ.Regular := h.2.1
  have : ν.Regular := k.2.1
  ext s _
  rw [s.measure_eq_iInf_isOpen μ,s.measure_eq_iInf_isOpen ν]
  exact iInf_congr fun u => iInf_congr fun _ => iInf_congr fun hu =>
    (h.2.2 _ hu).trans (k.2.2 _ hu).symm

theorem VariationMeasure.strip (h : VariationMeasure L T f v μ) :
    μ (Glass.strip L T) = μ univ := by
  refine le_antisymm (measure_mono (subset_univ _)) ?_
  rw [h.2.2 _ isOpen_univ,h.2.2 (Glass.strip L T) (isOpen_Ioo.prod isOpen_Ioo)]
  exact iSup_le fun g => mass_test _ ⟨g.property.1,g.property.1.2.2,g.property.2.2⟩

theorem VariationMeasure.test {s : Set Plane} (h : VariationMeasure L T f v μ)
    (hs : IsOpen s) (hp : UnitTest L T s φ) :
    |∫ z in Glass.strip L T, f z * fderiv ℝ φ z v| ≤ (μ s).toReal := by
  have : IsFiniteMeasure μ := h.1
  have bound {ψ : Test} (hq : UnitTest L T s ψ) : derivTest L T f v ψ ≤ (μ s).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ s),h.2.2 _ hs]
    exact mass_test _ hq
  have hn : UnitTest L T s (-φ) := by
    refine ⟨⟨hp.1.1.neg,hp.1.2.1.neg,by rw [tsupport_neg]; exact hp.1.2.2⟩,
      by rw [tsupport_neg]; exact hp.2.1,fun z => ?_⟩
    simpa only [Pi.neg_apply,abs_neg] using hp.2.2 z
  rw [abs_le,neg_le]
  exact ⟨bound hp,by simpa only [derivTest,fderiv_neg,neg_apply,mul_neg,
    integral_neg,neg_neg] using bound hn⟩

theorem derivTest_rect (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+S ≤ T) (hl : b+R ≤ L)
    (hs : tsupport φ ⊆ cropRect a b S R) (f : Test) (v : Plane) :
    (∫ z in strip L T, f z * fderiv ℝ φ z v) =
      ∫ z in cropRect a b S R, f z * fderiv ℝ φ z v := by
  have hsub : cropRect a b S R ⊆ strip L T :=
    Set.prod_mono (Ioo_subset_Ioo ha ht) (Ioo_subset_Ioo hb hl)
  have hz (z) (h : z ∉ cropRect a b S R) : f z * fderiv ℝ φ z v = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (mt (@hs z) h)]
    simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z h => hz z (mt (@hsub z) h)),
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]

end Glass.EntropyLocal12
