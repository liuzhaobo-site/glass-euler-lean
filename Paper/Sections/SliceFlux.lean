import Paper.Sections.ConeIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The time integral of the physical flux as a spatial profile. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace Glass

variable {γ L T s t : ℝ} {U : Path}

def fluxTime (γ : ℝ) (U : Path) (s t x : ℝ) : State :=
  ∫ r in s..t, flux γ (U r x)

private theorem integrable_substrip {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × ℝ → E} (h : IntegrableOn f (strip L T)) (hs : 0 ≤ s) (ht : t ≤ T) :
    Integrable f ((volume.restrict (Ioc s t)).prod (dx L)) := by
  have h' : IntegrableOn f (Ioo s t ×ˢ Ioo 0 L) :=
    h.mono_set (Set.prod_mono (Ioo_subset_Ioo hs ht) (Subset.refl _))
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    restrict_Ioo_eq_restrict_Ioc (a := s)] at h'
  exact h'

theorem flux_strip_integrable (hu : Admissible γ L T U) :
    IntegrableOn (fun z => flux γ (U z.1 z.2)) (strip L T) := by
  obtain ⟨K,hK,hsub,hval⟩ := hu.2.1
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn ((flux_smooth γ).continuousOn.mono hsub)
  have : IsFiniteMeasure (volume.restrict (strip L T)) := by
    rw [Measure.volume_eq_prod, strip, ← Measure.prod_restrict]
    infer_instance
  refine (integrable_const A).mono'
    (((flux_measurable γ).comp_aemeasurable hu.1.aemeasurable).aestronglyMeasurable) ?_
  filter_upwards [strip_mem hu hK.measurableSet hval] with z hz
  exact hA _ hz

/-- The same full-measure set of spatial points works for all time subintervals. -/
theorem flux_intervalIntegrable_ae (hu : Admissible γ L T U) (hT : 0 ≤ T) :
    ∀ᵐ x ∂dx L, IntervalIntegrable (fun r => flux γ (U r x)) volume 0 T := by
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have hi := integrable_substrip (flux_strip_integrable hu) le_rfl le_rfl
  filter_upwards [hi.prod_left_ae] with x hx
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hx

theorem fluxTime_integrable (hu : Admissible γ L T U)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    Integrable (fluxTime γ U s t) (dx L) := by
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  unfold fluxTime
  simp only [intervalIntegral.integral_of_le hst]
  exact (integrable_substrip (flux_strip_integrable hu) hs.1 ht.2).integral_prod_right

/-- Fubini for the flux term of a weak spatial moment. -/
theorem fluxTime_swap (hu : Admissible γ L T U) (i : Fin 3)
    (ψ : ℝ → ℝ) (hp : ContDiff ℝ ∞ ψ)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    (∫ r in s..t, ∫ x, flux γ (U r x) i * deriv ψ x ∂dx L) =
      ∫ x, fluxTime γ U s t x i * deriv ψ x ∂dx L := by
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have hm : Measurable (fun u : State => flux γ u i) :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous.measurable.comp (flux_measurable γ)
  have hd : ContinuousOn (fun u : State => flux γ u i) {u | Physical γ u} :=
    ((contDiffOn_piLp _).mp (flux_smooth γ) i).continuousOn
  have hw := strip_integrable hu hm hd ((hp.continuous_deriv (by simp)).comp continuous_snd)
  have hi := integrable_substrip (flux_strip_integrable hu) hs.1 ht.2
  rw [intervalIntegral.integral_of_le hst]
  refine (integral_integral_swap (f := fun r x => flux γ (U r x) i * deriv ψ x)
    (integrable_substrip hw hs.1 ht.2)).trans ?_
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with x hx
  rw [integral_mul_const, fluxTime, intervalIntegral.integral_of_le hst]
  exact congrArg (fun y => y * deriv ψ x)
    ((EuclideanSpace.proj i : State →L[ℝ] ℝ).integral_comp_comm hx)

end Glass
