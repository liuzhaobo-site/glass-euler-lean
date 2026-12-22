import Paper.Sections.Moment
import Paper.Sections.RelativeFlux
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Glass

variable {γ L T : ℝ} {U : Path} {E : State → ℝ} {w : ℝ × ℝ → ℝ}

theorem relative_meas (γ : ℝ) (u : State) : Measurable (relativeEntropy γ u) :=
  (measurable_const.sub (entropy_measurable γ)).add
    ((fderiv ℝ (entropy γ) u).continuous.measurable.comp
      (measurable_id.sub measurable_const))

theorem slice_integrable (hu : Admissible γ L T U) (hc : TimeContinuous L T U)
    (hem : Measurable E) (he : ContinuousOn E {u | Physical γ u})
    {t : ℝ} (ht : t ∈ Icc 0 T) : Integrable (fun x => E (U t x)) (dx L) := by
  obtain ⟨K,hK,hp,hv⟩ := hu.2.1
  obtain ⟨A,ha⟩ := hK.exists_bound_of_continuousOn (he.mono hp)
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  refine (integrable_const A).mono'
    (hem.comp_aemeasurable (hc t ht).1.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hv t ht] with x hx using ha _ hx

/-- Continuity of weighted entropy on moving sections, from L¹ time continuity alone. -/
theorem weighted_continuous (hg : 1 < γ) (hu : Admissible γ L T U)
    (hc : TimeContinuous L T U) (hem : Measurable E)
    (he : ContDiffOn ℝ ∞ E {u | Physical γ u})
    (hw : Continuous w) (hb : ∀ z, ‖w z‖ ≤ 1) :
    ContinuousOn (fun t => ∫ x, E (U t x) * w (t,x) ∂dx L) (Icc 0 T) := by
  obtain ⟨K,hK,hp,hv⟩ := hu.2.1
  have hd : ContDiffOn ℝ 1 E {u | Physical γ u} := he.of_le (by decide)
  obtain ⟨C,hC⟩ := ((hd.locallyLipschitzOn (physical_convex hg)).mono
    hp).exists_lipschitzOnWith_of_compact hK
  have hm (t : ℝ) : AEStronglyMeasurable (fun x => w (t,x)) (dx L) :=
    (hw.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hI := fun {s : ℝ} (hs : s ∈ Icc 0 T) =>
    slice_integrable hu hc hem he.continuousOn hs
  have hi {s : ℝ} (hs : s ∈ Icc 0 T) (t : ℝ) :
      Integrable (fun x => E (U s x) * w (t,x)) (dx L) :=
    (hI hs).mul_bdd (hm t) (Eventually.of_forall fun x => hb (t,x))
  intro s hs
  have hfix : Tendsto (fun t => ∫ x, E (U s x) * w (t,x) ∂dx L)
      (𝓝[Icc 0 T] s) (𝓝 (∫ x, E (U s x) * w (s,x) ∂dx L)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖E (U s x)‖) _ _ (hI hs).norm
    · filter_upwards with x
      exact (continuous_const.mul (hw.comp
        (continuous_id.prodMk continuous_const))).continuousWithinAt
    · exact Eventually.of_forall fun t => (hi hs t).aestronglyMeasurable
    · filter_upwards with t
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
  have hdiff : Tendsto (fun t => (∫ x, E (U t x) * w (t,x) ∂dx L) -
      ∫ x, E (U s x) * w (t,x) ∂dx L) (𝓝[Icc 0 T] s) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun t => (C : ℝ) * l1 L (U t) (U s))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [← integral_sub (hi ht t) (hi hs t), l1, ← integral_const_mul]
      apply (norm_integral_le_integral_norm _).trans
      refine integral_mono_ae ((hi ht t).sub (hi hs t)).norm
        ((((hc t ht).1.sub (hc s hs).1).norm).const_mul _) ?_
      filter_upwards [hv t ht,hv s hs] with x hx hy
      change ‖E (U t x) * w (t,x) - E (U s x) * w (t,x)‖ ≤ _
      rw [← sub_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hb _)).trans (hC.norm_sub_le hx hy)
    · simpa only [mul_zero] using (hc s hs).2.const_mul (C : ℝ)
  simpa only [ContinuousWithinAt, sub_add_cancel, zero_add] using hdiff.add hfix

end Glass
