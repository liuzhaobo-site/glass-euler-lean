import Paper.Sections.ConeTest
import Paper.Sections.Weighted

/-! Distributional time inequality for the cone-weighted relative entropy. -/

open MeasureTheory Set Filter
open scoped ContDiff
namespace Glass

variable {γ L T : ℝ} {U : Path}

theorem flux_measurable (γ : ℝ) : Measurable (flux γ) := by
  have hc (i : Fin 3) : Measurable (fun u : State => u i) :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous.measurable
  have hp : Measurable (pressure γ) :=
    (measurable_const.div (hc 0)).mul ((hc 2).sub (((hc 1).pow_const 2).div_const 2))
  let F := fun z : ℝ × ℝ => triple (-z.1) z.2 (z.2 * z.1)
  have hF : ContDiff ℝ ∞ F := by
    apply (contDiff_piLp _).mpr
    intro i
    fin_cases i
    · exact contDiff_fst.neg
    · exact contDiff_snd
    · exact contDiff_snd.mul contDiff_fst
  exact hF.continuous.measurable.comp ((hc 1).prodMk hp)

theorem relativeFlux_meas (γ : ℝ) (u : State) : Measurable (relativeFlux γ u) :=
  (fderiv ℝ (entropy γ) u).continuous.measurable.comp
    ((flux_measurable γ).sub measurable_const)

/-- Transfer slice-wise membership to the product measure via a measurable
representative. No joint pointwise bounds are required of the chosen U. -/
theorem strip_mem (hu : Admissible γ L T U) {K : Set State} (hK : MeasurableSet K)
    (h : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, U t x ∈ K) :
    ∀ᵐ z ∂volume.restrict (strip L T), U z.1 z.2 ∈ K := by
  let f : ℝ × ℝ → State := fun z => U z.1 z.2
  have hm := hu.1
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

theorem strip_integrable (hu : Admissible γ L T U) {E : State → ℝ} {w : Test}
    (hem : Measurable E) (he : ContinuousOn E {u | Physical γ u}) (hw : Continuous w) :
    IntegrableOn (fun z => E (U z.1 z.2) * w z) (strip L T) := by
  obtain ⟨K, hK, hsub, hval⟩ := hu.2.1
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (he.mono hsub)
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := 0) (b := T)).prod
    (isCompact_Icc (a := 0) (b := L))).exists_bound_of_continuousOn hw.continuousOn
  have : IsFiniteMeasure (volume.restrict (strip L T)) := by
    rw [Measure.volume_eq_prod, strip, ← Measure.prod_restrict]
    infer_instance
  refine (integrable_const (A * B)).mono'
    (((hem.comp_aemeasurable hu.1.aemeasurable).mul hw.aemeasurable).aestronglyMeasurable) ?_
  filter_upwards [strip_mem hu hK.measurableSet hval,
    ae_restrict_mem (show MeasurableSet (strip L T) from
      measurableSet_Ioo.prod measurableSet_Ioo)] with z hz h'
  rw [norm_mul]
  exact mul_le_mul (hA _ hz) (hB _ ⟨Ioo_subset_Icc_self h'.1, Ioo_subset_Icc_self h'.2⟩)
    (norm_nonneg _) ((norm_nonneg _).trans (hA _ hz))

theorem cone_integral {a b C : ℝ} {u : State}
    (hg : 1 < γ) (hu : Admissible γ L T U) (ha : 0 ≤ a) (hb : b ≤ L) (hC : 0 < C)
    (hbound : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L,
      |relativeFlux γ u (U t x)| ≤ C * relativeEntropy γ u (U t x))
    (θ : ℝ → ℝ) (ht : ContDiff ℝ ∞ θ) (_htc : HasCompactSupport θ)
    (hts : tsupport θ ⊆ Ioo 0 T) (htn : ∀ t, 0 ≤ θ t) :
    0 ≤ ∫ t in Ioo (0 : ℝ) T,
      (∫ x, relativeEntropy γ u (U t x) * coneWeight a b C (t,x) ∂dx L) * deriv θ t := by
  let φ := coneTest a b C θ
  let E := relativeEntropy γ u
  let Q := relativeFlux γ u
  have hφ : IsTest L T φ := coneTest_valid ha hb hC ht hts
  have hd (v : ℝ × ℝ) : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hE := (relative_pair hg u).1.continuousOn
  have hQ := (relative_pair hg u).2.1.continuousOn
  have ht' := ht.continuous_deriv (by simp)
  have hi := strip_integrable hu (relative_meas γ u) hE
    ((coneWeight_smooth a b C).continuous.mul (ht'.comp continuous_fst))
  have hw := relative_distribution hg hu u hφ (coneTest_nonneg _ _ _ htn)
  have hz := strip_mem hu (K := {v | |Q v| ≤ C * E v})
    (measurableSet_le (continuous_abs.measurable.comp (relativeFlux_meas γ u))
      (measurable_const.mul (relative_meas γ u))) hbound
  have h : 0 ≤ ∫ z in strip L T,
      E (U z.1 z.2) * (coneWeight a b C z * deriv θ z.1) := by
    refine hw.trans (integral_mono_ae
      ((strip_integrable hu (relative_meas γ u) hE (hd (1,0))).add
        (strip_integrable hu (relativeFlux_meas γ u) hQ (hd (0,1)))) hi ?_)
    filter_upwards [hz] with z h'
    exact (coneTest_bound (a := a) (b := b) ht htn
      (show |Q (U z.1 z.2)| ≤ C * E (U z.1 z.2) from h') z).trans_eq (mul_assoc _ _ _)
  change IntegrableOn (fun z => E (U z.1 z.2) * (coneWeight a b C z * deriv θ z.1))
    (strip L T) at hi
  rw [Measure.volume_eq_prod, strip] at h hi
  rw [setIntegral_prod _ hi] at h
  simpa only [dx, E, ← mul_assoc, integral_mul_const] using h

end Glass
