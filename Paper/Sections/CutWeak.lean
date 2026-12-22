import Paper.Sections.ConeIntegral

/-! Time cutoffs for spatially supported tests, including tests nonzero on
the initial and final time slices. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff
namespace Glass

variable {γ L T : ℝ} {U : Path} {E Q : State → ℝ} {φ : Test} {θ : ℝ → ℝ}

def sectionValue (L : ℝ) (U : Path) (E : State → ℝ) (φ : Test) (t : ℝ) :=
  ∫ x, E (U t x) * φ (t,x) ∂dx L

def sectionRate (L : ℝ) (U : Path) (E Q : State → ℝ) (φ : Test) (t : ℝ) :=
  ∫ x, E (U t x) * fderiv ℝ φ (t,x) (1,0) +
    Q (U t x) * fderiv ℝ φ (t,x) (0,1) ∂dx L

def cutTest (θ : ℝ → ℝ) (φ : Test) (z : ℝ × ℝ) := θ z.1 * φ z

theorem cutTest_valid (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ univ ×ˢ Ioo 0 L)
    (hθ : ContDiff ℝ ∞ θ) (hθs : tsupport θ ⊆ Ioo 0 T) :
    IsTest L T (cutTest θ φ) := by
  have hs : tsupport (cutTest θ φ) ⊆ (Prod.fst ⁻¹' tsupport θ) ∩ tsupport φ := by
    apply closure_minimal _ (((isClosed_tsupport θ).preimage continuous_fst).inter
      (isClosed_tsupport φ))
    intro z hz
    change θ z.1 * φ z ≠ 0 at hz
    exact ⟨subset_closure (left_ne_zero_of_mul hz), subset_closure (right_ne_zero_of_mul hz)⟩
  have hsub : tsupport (cutTest θ φ) ⊆ strip L T :=
    fun _ hz => ⟨hθs (hs hz).1, (hφs (hs hz).2).2⟩
  refine ⟨(hθ.comp contDiff_fst).mul hφ, ?_, hsub⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport _)
    (hsub.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

theorem cutTest_deriv (hφ : ContDiff ℝ ∞ φ) (hθ : ContDiff ℝ ∞ θ) (z : ℝ × ℝ) :
    fderiv ℝ (cutTest θ φ) z (1,0) =
      θ z.1 * fderiv ℝ φ z (1,0) + φ z * deriv θ z.1 ∧
    fderiv ℝ (cutTest θ φ) z (0,1) = θ z.1 * fderiv ℝ φ z (0,1) := by
  have ht := (hθ.differentiable (by simp) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have hp := (hφ.differentiable (by simp) z).hasFDerivAt
  have hd := (ht.mul hp).fderiv
  change fderiv ℝ (cutTest θ φ) z = _ at hd
  rw [hd]
  change θ z.1 * fderiv ℝ φ z (1,0) + φ z * fderiv ℝ θ z.1 1 = _ ∧
    θ z.1 * fderiv ℝ φ z (0,1) + φ z * fderiv ℝ θ z.1 0 = _
  simp [fderiv_eq_smul_deriv]

theorem sectionValue_integrable (hu : Admissible γ L T U)
    (hem : Measurable E) (he : ContinuousOn E {u | Physical γ u}) (hφ : Continuous φ) :
    IntegrableOn (sectionValue L U E φ) (Ioo 0 T) := by
  have hi := strip_integrable hu hem he hφ
  rw [IntegrableOn, Measure.volume_eq_prod, strip, ← Measure.prod_restrict] at hi
  exact hi.integral_prod_left

theorem weak_integrable (hu : Admissible γ L T U)
    (hem : Measurable E) (he : ContinuousOn E {u | Physical γ u})
    (hqm : Measurable Q) (hq : ContinuousOn Q {u | Physical γ u}) (hφ : ContDiff ℝ ∞ φ) :
    IntegrableOn (fun z => E (U z.1 z.2) * fderiv ℝ φ z (1,0) +
      Q (U z.1 z.2) * fderiv ℝ φ z (0,1)) (strip L T) := by
  have hd (v : ℝ × ℝ) : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (strip_integrable hu hem he (hd (1,0))).add (strip_integrable hu hqm hq (hd (0,1)))

theorem sectionRate_integrable (hu : Admissible γ L T U)
    (hem : Measurable E) (he : ContinuousOn E {u | Physical γ u})
    (hqm : Measurable Q) (hq : ContinuousOn Q {u | Physical γ u}) (hφ : ContDiff ℝ ∞ φ) :
    IntegrableOn (sectionRate L U E Q φ) (Ioo 0 T) := by
  have hi := weak_integrable hu hem he hqm hq hφ
  rw [IntegrableOn, Measure.volume_eq_prod, strip, ← Measure.prod_restrict] at hi
  exact hi.integral_prod_left

theorem weak_eq_sectionRate (hu : Admissible γ L T U)
    (hem : Measurable E) (he : ContinuousOn E {u | Physical γ u})
    (hqm : Measurable Q) (hq : ContinuousOn Q {u | Physical γ u}) (hφ : ContDiff ℝ ∞ φ) :
    weak L T U E Q φ = ∫ t in Ioo (0 : ℝ) T, sectionRate L U E Q φ t := by
  have hi := weak_integrable hu hem he hqm hq hφ
  unfold weak
  rw [Measure.volume_eq_prod, strip] at hi ⊢
  exact setIntegral_prod _ hi

private theorem strip_time_factor {F : Test} {w : ℝ → ℝ}
    (hi : IntegrableOn F (strip L T)) (hw : Continuous w) :
    IntegrableOn (fun z => F z * w z.1) (strip L T) ∧
      (∫ z in strip L T, F z * w z.1) =
        ∫ t in Ioo (0 : ℝ) T, (∫ x, F (t,x) ∂dx L) * w t := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    hw.continuousOn
  have hb : ∀ᵐ z ∂volume.restrict (strip L T), ‖w z.1‖ ≤ B := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (strip L T) from
      measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    exact hB _ (Ioo_subset_Icc_self hz.1)
  have hj : IntegrableOn (fun z => F z * w z.1) (strip L T) :=
    Integrable.mul_bdd hi (hw.comp continuous_fst).aestronglyMeasurable hb
  refine ⟨hj,?_⟩
  rw [Measure.volume_eq_prod, strip] at hj ⊢
  rw [setIntegral_prod _ hj]
  simp only [dx, integral_mul_const]

/-- Expanding a time cutoff gives a derivative of the cutoff against the
section value and a cutoff against the original rate. -/
theorem weak_cut (hu : Admissible γ L T U)
    (hem : Measurable E) (he : ContinuousOn E {u | Physical γ u})
    (hqm : Measurable Q) (hq : ContinuousOn Q {u | Physical γ u})
    (hφ : ContDiff ℝ ∞ φ) (hθ : ContDiff ℝ ∞ θ) :
    weak L T U E Q (cutTest θ φ) =
      (∫ t in Ioo (0 : ℝ) T, sectionValue L U E φ t * deriv θ t) +
      (∫ t in Ioo (0 : ℝ) T, sectionRate L U E Q φ t * θ t) := by
  obtain ⟨hi,hi'⟩ := strip_time_factor (strip_integrable hu hem he hφ.continuous)
    (hθ.continuous_deriv (by simp))
  obtain ⟨hj,hj'⟩ := strip_time_factor (weak_integrable hu hem he hqm hq hφ) hθ.continuous
  unfold weak
  refine Eq.trans ?_ (congrArg₂ (· + ·) hi' hj')
  rw [← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards with z
  rw [(cutTest_deriv hφ hθ z).1, (cutTest_deriv hφ hθ z).2]
  ring

end Glass
