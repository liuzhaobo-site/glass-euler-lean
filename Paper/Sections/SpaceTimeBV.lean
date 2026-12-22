import Paper.Sections.TestSlice
import Paper.Sections.TestVariation
import Paper.Sections.BVCoord

open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace Glass

variable {γ L T ρ D : ℝ} {U : Path}

theorem spatial_deriv_bound {φ : Test} (hu : Admissible γ L T U)
    (hb : TimeContinuous L T U) (hL : 0 < L) (hT : 0 < T)
    (hp : IsTest L T φ) (hφ : ∀ z, |φ z| ≤ 1)
    {E : State → ℝ} (hm : Measurable E) (he : ContinuousOn E {u | Physical γ u})
    (ht : ∀ t ∈ Icc 0 T, ∀ h : ℝ, 0 < h → h < L →
      (∫ x in Ioo 0 (L-h), |E (U t (x+h)) - E (U t x)|) ≤ D*h) :
    |∫ z in strip L T, E (U z.1 z.2) * fderiv ℝ φ z (0,1)| ≤ D*T := by
  have hv : IntegrableOn (fun z => E (U z.1 z.2)) (strip L T) := by
    simpa using strip_integrable hu hm he (continuous_const (y := (1:ℝ)))
  refine test_strip hp hT hv ?_
  intro t h
  obtain ⟨h₁,h₂,h₃,_⟩ := test_slice hp t
  exact test_variation hL (slice_integrable hu hb hm he (Ioo_subset_Icc_self h))
    h₁ h₂ h₃ (fun x => hφ (t,x)) (ht t (Ioo_subset_Icc_self h))

/-- Distributional BV in each conserved component with separate scalar tests. -/
def StripBV (L T : ℝ) (U : Path) (M : ℝ) : Prop :=
  IntegrableOn (fun z => U z.1 z.2) (strip L T) ∧
  ∀ i : Fin 3, ∀ φ ψ : Test, IsTest L T φ → IsTest L T ψ →
    (∀ z, |φ z| ≤ 1) → (∀ z, |ψ z| ≤ 1) →
    |∫ z in strip L T, U z.1 z.2 i *
      (fderiv ℝ φ z (1,0) + fderiv ℝ ψ z (0,1))| ≤ M

theorem strip_bv (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ L T ρ : ℝ, 0 < L → 0 < T → 0 < ρ → ρ ≤ r →
      ∀ U, Admissible γ L T U → Budget L T p ρ U → StripBV L T U (C*ρ*T) := by
  obtain ⟨r,C,hr,hC,est⟩ := slope_bound_with_integrable hg hp
  refine ⟨r,C+1,hr,by positivity,?_⟩
  intro L T ρ hL hT hρ hr' U hu hb
  constructor
  · obtain ⟨K,hK,_,hsub⟩ := hu.2.1
    obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (continuousOn_id : ContinuousOn id K)
    have : IsFiniteMeasure (volume.restrict (strip L T)) := by
      rw [Measure.volume_eq_prod, strip, ← Measure.prod_restrict]
      infer_instance
    refine (integrable_const M).mono' hu.1 ?_
    filter_upwards [strip_mem hu hK.measurableSet hsub] with z hz
    exact hM _ hz
  intro i φ ψ hφ hψ bφ bψ
  have e : Continuous (fun x : State => x i) := (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous
  have m : Measurable (fun x => flux γ x i) := e.measurable.comp (flux_measurable γ)
  have f : ContinuousOn (fun x => flux γ x i) {u | Physical γ u} :=
    e.comp_continuousOn (flux_smooth γ).continuousOn
  have hv := spatial_deriv_bound hu hb.1 hL hT hψ bψ e.measurable e.continuousOn
    (D := ρ) (fun t ht h hh hl =>
      coordinate_translation (f := U t) i hh hl hρ ((le_add_left le_rfl).trans (hb.2 t ht).2))
  have hw := spatial_deriv_bound hu hb.1 hL hT hφ bφ m f (D := C*ρ)
    (fun t ht h hh hl => by
      obtain ⟨hi,hs⟩ := est L ρ h hρ hr' hh hl U t (hb.2 t ht)
      exact flux_translation i hh hi hs)
  have h₁ := strip_integrable hu e.measurable e.continuousOn
    ((hφ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := ((1,0) : ℝ × ℝ))))
  have h₂ := strip_integrable hu m f
    ((hφ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := ((0,1) : ℝ × ℝ))))
  have h₃ := strip_integrable hu e.measurable e.continuousOn
    ((hψ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := ((0,1) : ℝ × ℝ))))
  have he := hu.2.2.1 i φ hφ
  unfold weak at he
  rw [integral_add h₁ h₂] at he
  simp_rw [mul_add]
  rw [integral_add h₁ h₃,eq_neg_of_add_eq_zero_left he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add hw hv).trans_eq (by ring)

end Glass
