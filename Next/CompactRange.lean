import Paper.Sections.ResidualLimit

/-! The Fubini and bounded integrand arguments of ConeIntegral with no
distributional equation or entropy inequality assumed for U. -/
open MeasureTheory Set Filter
namespace Glass

variable {γ L T : ℝ} {U : Path} {K : Set State}

def CompactRange (L T : ℝ) (K : Set State) (U : Path) : Prop :=
  StripMeasurable L T U ∧ ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, U t x ∈ K

theorem strip_range_mem (hu : StripMeasurable L T U) {K : Set State} (hK : MeasurableSet K)
    (h : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, U t x ∈ K) :
    ∀ᵐ z ∂volume.restrict (strip L T), U z.1 z.2 ∈ K := by
  let f : ℝ × ℝ → State := fun z => U z.1 z.2
  have hm := hu
  unfold StripMeasurable at hm
  let g := hm.mk f
  have hgm : Measurable g := hm.stronglyMeasurable_mk.measurable
  have he : f =ᵐ[volume.restrict (strip L T)] g := hm.ae_eq_mk
  suffices hh : ∀ᵐ z ∂volume.restrict (strip L T), g z ∈ K by
    filter_upwards [he, hh] with z hz hz'
    change f z ∈ K
    rwa [hz]
  rw [Measure.volume_eq_prod, strip, ← Measure.prod_restrict] at he ⊢
  apply (Measure.ae_prod_iff_ae_ae (hgm hK)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioo, Measure.ae_ae_of_ae_prod he] with t ht ht'
  filter_upwards [ht', h t (Ioo_subset_Icc_self ht)] with x hx hx'
  rw [← hx]
  exact hx'

theorem range_integrable (hu : CompactRange L T K U) (hK : IsCompact K) {E : State → ℝ} {w : Test}
    (hem : Measurable E) (he : ContinuousOn E K) (hw : Continuous w) :
    IntegrableOn (fun z => E (U z.1 z.2) * w z) (strip L T) := by
  obtain ⟨hm,hval⟩ := hu
  unfold StripMeasurable at hm
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn he
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := 0) (b := T)).prod
    (isCompact_Icc (a := 0) (b := L))).exists_bound_of_continuousOn hw.continuousOn
  have : IsFiniteMeasure (volume.restrict (strip L T)) := by
    rw [Measure.volume_eq_prod, strip, ← Measure.prod_restrict]
    infer_instance
  refine (integrable_const (A * B)).mono'
    (((hem.comp_aemeasurable hm.aemeasurable).mul hw.aemeasurable).aestronglyMeasurable) ?_
  filter_upwards [strip_range_mem hm hK.measurableSet hval,
    ae_restrict_mem (show MeasurableSet (strip L T) from
      measurableSet_Ioo.prod measurableSet_Ioo)] with z hz h'
  rw [norm_mul]
  exact mul_le_mul (hA _ hz) (hB _ ⟨Ioo_subset_Icc_self h'.1, Ioo_subset_Icc_self h'.2⟩)
    (norm_nonneg _) ((norm_nonneg _).trans (hA _ hz))

theorem range_pair_integrable (hg : 1 < γ) (hu : CompactRange L T K U)
    (hc : IsCompact K) (hk : K ⊆ {u | Physical γ u})
    {E Q : State → ℝ} (h : EntropyPair γ E Q) {φ : Test} (hφ : IsTest L T φ) :
    IntegrableOn (weakFn U E Q φ) (strip L T) := by
  obtain ⟨G,hm,he⟩ := physical_measurable_extension hg h.1.continuousOn
  obtain ⟨J,hn,hq⟩ := physical_measurable_extension hg h.2.1.continuousOn
  have hd (v : ℝ × ℝ) : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi := range_integrable hu hc hm ((h.1.continuousOn.congr he).mono hk) (hd (1,0))
  have hj := range_integrable hu hc hn ((h.2.1.continuousOn.congr hq).mono hk) (hd (0,1))
  refine (hi.add hj).congr_fun_ae ?_
  filter_upwards [strip_range_mem hu.1 hc.measurableSet hu.2] with z hz
  simp only [Pi.add_apply,weakFn,he (hk hz),hq (hk hz)]

end Glass
