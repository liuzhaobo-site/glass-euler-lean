import Paper.Sections.CutTime
import Paper.Sections.CutWeak
import Paper.Sections.JoinTest

/-! Boundary terms for the conservation laws and the entropy inequality on
a time slab. The test may be nonzero at both time endpoints. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff
namespace Glass

variable {γ L T : ℝ} {U : Path} {φ : Test} {E Q : State → ℝ}

/-- Only values on physical states enter the formula. In particular no
global measurability assumption on the entropy pair is needed. -/
theorem trace_identity (hg : 1 < γ) (hu : Admissible γ L T U) (hc : TimeContinuous L T U)
    (he : ContDiffOn ℝ ∞ E {u | Physical γ u}) (hf : ContinuousOn Q {u | Physical γ u})
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    IntegrableOn (weakFn U E Q φ) (strip L T) ∧
    ContinuousOn (sectionValue L U E φ) (Icc 0 T) ∧
    IntegrableOn (sectionRate L U E Q φ) (Ioo 0 T) ∧
    weak L T U E Q φ = (∫ t in Ioo (0:ℝ) T, sectionRate L U E Q φ t) ∧
    ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ →
      weak L T U E Q (cutTest θ φ) =
        (∫ t in Ioo (0:ℝ) T, sectionValue L U E φ t * deriv θ t) +
        (∫ t in Ioo (0:ℝ) T, sectionRate L U E Q φ t * θ t) := by
  obtain ⟨G,hm,hg'⟩ := physical_measurable_extension hg he.continuousOn
  obtain ⟨J,hm',hj'⟩ := physical_measurable_extension hg hf
  have hG := he.continuousOn.congr hg'
  have hJ := hf.congr hj'
  have hval : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, Physical γ (U t x) := by
    obtain ⟨K,_,hK,h⟩ := hu.2.1
    exact fun t ht => (h t ht).mono fun _ hx => hK hx
  have hstrip := strip_mem hu (physical_open hg).measurableSet hval
  have heq (ψ : Test) : weakFn U E Q ψ =ᵐ[volume.restrict (strip L T)] weakFn U G J ψ := by
    filter_upwards [hstrip] with z hz
    rw [weakFn, weakFn, hg' hz, hj' hz]
  have hw (ψ : Test) : weak L T U E Q ψ = weak L T U G J ψ := integral_congr_ae (heq ψ)
  have hv : sectionValue L U G φ =ᵐ[volume.restrict (Ioo 0 T)] sectionValue L U E φ := by
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro t ht
    apply integral_congr_ae
    filter_upwards [hval t (Ioo_subset_Icc_self ht)] with x hx
    exact congrArg (· * φ (t,x)) (hg' hx)
  have hr : sectionRate L U G J φ =ᵐ[volume.restrict (Ioo 0 T)] sectionRate L U E Q φ := by
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro t ht
    apply integral_congr_ae
    filter_upwards [hval t (Ioo_subset_Icc_self ht)] with x hx
    rw [hg' hx, hj' hx]
  refine ⟨(weak_integrable hu hm hG hm' hJ hφ).congr_fun_ae (heq φ).symm,
    cut_moment_continuous hg hu hc he hφ.continuous hφc,
    (sectionRate_integrable hu hm hG hm' hJ hφ).congr_fun_ae hr,
    (hw φ).trans ((weak_eq_sectionRate hu hm hG hm' hJ hφ).trans (integral_congr_ae hr)), ?_⟩
  intro θ hθ
  rw [hw, weak_cut hu hm hG hm' hJ hφ hθ]
  apply congrArg₂ (· + ·)
  · apply integral_congr_ae
    filter_upwards [hv] with t ht using congrArg (· * deriv θ t) ht
  · apply integral_congr_ae
    filter_upwards [hr] with t ht using congrArg (· * θ t) ht

theorem trace_conservation (hg : 1 < γ) (hT : 0 < T)
    (hu : Admissible γ L T U) (hc : TimeContinuous L T U) (i : Fin 3)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ univ ×ˢ Ioo 0 L) :
    IntegrableOn (weakFn U (fun u => u i) (fun u => flux γ u i) φ) (strip L T) ∧
    sectionValue L U (fun u => u i) φ T - sectionValue L U (fun u => u i) φ 0 =
      weak L T U (fun u => u i) (fun u => flux γ u i) φ := by
  have he : ContDiffOn ℝ ∞ (fun u : State => u i) {u | Physical γ u} :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).contDiff.contDiffOn
  have hf : ContinuousOn (fun u : State => flux γ u i) {u | Physical γ u} :=
    ((contDiffOn_piLp _).mp (flux_smooth γ) i).continuousOn
  obtain ⟨hi,hm,hb,hw,hcut⟩ := trace_identity hg hu hc he hf hφ hφc
  refine ⟨hi,?_⟩
  rw [hw]
  apply cut_time_eq hT hm hb
  intro θ hθ _ hs
  rw [← hcut θ hθ]
  exact hu.2.2.1 i _ (cutTest_valid hφ hφs hθ hs)

theorem trace_entropy (hg : 1 < γ) (hT : 0 < T)
    (hu : Admissible γ L T U) (hc : TimeContinuous L T U) (he : EntropyPair γ E Q)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ univ ×ˢ Ioo 0 L) (hn : ∀ z, 0 ≤ φ z) :
    IntegrableOn (weakFn U E Q φ) (strip L T) ∧
    sectionValue L U E φ T - sectionValue L U E φ 0 ≤ weak L T U E Q φ := by
  obtain ⟨hi,hm,hb,hw,hcut⟩ := trace_identity hg hu hc he.1 he.2.1.continuousOn hφ hφc
  refine ⟨hi,?_⟩
  rw [hw]
  apply cut_time_le hT hm hb
  intro θ hθ _ hs hn'
  rw [← hcut θ hθ]
  exact hu.2.2.2 E Q he _ (cutTest_valid hφ hφs hθ hs) (fun z => mul_nonneg (hn' _) (hn z))

end Glass
