import Next.SampleStep
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter MeasureTheory
open scoped Topology
namespace Glass

theorem sampleAt_tendsto (x : ℝ) :
    Tendsto (fun n => sampleAt n x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  rw [Real.dist_eq]
  exact sampleAt_close n x

/-- Sampling factors through the countable cell indices. No global
measurability of the original function is required. -/
theorem sample_stronglyMeasurable {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (n : ℕ) :
    StronglyMeasurable (fun x => f (sampleAt n x)) := by
  have h : StronglyMeasurable (fun k : ℤ => f (((k:ℝ)+1/2) / ((n:ℝ)+1))) :=
    StronglyMeasurable.of_discrete
  exact h.comp_measurable (measurable_id.mul_const ((n:ℝ)+1)).floor

theorem sample_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℝ → E} (hf : BoundedVariationOn f (Ioo 0 1)) :
    Tendsto (fun n => ∫ x in Ioo (0:ℝ) 1, ‖f (sampleAt n x)-f x‖) atTop (𝓝 0) := by
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => f (sampleAt n x)) atTop (𝓝 (f x)) := by
    filter_upwards [hf.locallyBoundedVariationOn.ae_differentiableWithinAt measurableSet_Ioo,
      ae_restrict_mem measurableSet_Ioo] with x hd hx
    exact (hd.differentiableAt (isOpen_Ioo.mem_nhds hx)).continuousAt.tendsto.comp
      (sampleAt_tendsto x)
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => f (sampleAt n x)) μ :=
    (sample_stronglyMeasurable f n).aestronglyMeasurable
  have hf' := aestronglyMeasurable_of_tendsto_ae atTop hm hl
  let M := (eVariationOn f (Ioo 0 1)).toReal
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖‖f (sampleAt n x)-f x‖‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_norm,← dist_eq_norm_sub]
    exact hf.dist_le (sampleAt_mem n hx) hx
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => ‖f (sampleAt n x)-f x‖) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hl] with x hx
    simpa only [dist_eq_norm_sub] using tendsto_iff_dist_tendsto_zero.mp hx
  have hi : Integrable (fun _ : ℝ => M) μ := integrable_const M
  simpa only [integral_zero,Pi.sub_apply,μ] using tendsto_integral_of_dominated_convergence
    (f := fun _ => (0:ℝ)) (fun _ => M) (fun n => ((hm n).sub hf').norm) hi hb ht

end Glass
