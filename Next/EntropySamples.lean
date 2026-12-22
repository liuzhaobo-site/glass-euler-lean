import Paper.Sections.ReverseTarget
import Paper.Sections.InterpError

/-! §6.2. A Lipschitz observable of the terminal trace gives continuous
middle-half averages even when the trace is only continuous in L¹. -/
open Set MeasureTheory Filter
open scoped NNReal
namespace Glass

private theorem observable_integrable {f : Profile} (hf : Integrable f (dx 1))
    {E : State → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E) :
    Integrable (fun x => E (f x)) (dx 1) := by
  have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
  refine ((hf.norm.const_mul (K : ℝ)).add (integrable_const ‖E 0‖)).mono'
    (hE.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => (norm_le_norm_sub_add (E (f x)) (E 0)).trans
    (add_le_add_left ?_ _)
  simpa only [dist_eq_norm_sub, sub_zero] using hE.dist_le_mul (f x) 0

private theorem observable_integral_dist {f g : Profile} (hf : Integrable f (dx 1))
    (hg : Integrable g (dx 1)) {s : Set ℝ} (hs : s ⊆ Ioo 0 1)
    {E : State → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E) :
    dist (∫ x in s, E (f x)) (∫ x in s, E (g x)) ≤ (K : ℝ) * l1 1 f g := by
  have hi : IntegrableOn (fun x => (K : ℝ) * ‖f x - g x‖) (Ioo 0 1) :=
    (hf.sub hg).norm.const_mul _
  rw [dist_eq_norm_sub, ← integral_sub
    (IntegrableOn.mono_set (observable_integrable hf hE) hs)
    (IntegrableOn.mono_set (observable_integrable hg hE) hs)]
  refine (norm_integral_le_of_norm_le (hi.mono_set hs) ?_).trans ?_
  · refine Eventually.of_forall fun x => ?_
    simpa only [dist_eq_norm_sub] using hE.dist_le_mul (f x) (g x)
  · refine (setIntegral_mono_set hi (Eventually.of_forall fun _ =>
      mul_nonneg K.coe_nonneg (norm_nonneg _)) hs.eventuallySubset).trans_eq ?_
    rw [integral_const_mul]
    rfl

theorem trial_samples_continuous {X : Type*} [TopologicalSpace X] {H : ℝ} {U : X → Path}
    (h : TrialContinuous H U) (hH : 0 ≤ H) {n : ℕ} (hn : 0 < n)
    {E : State → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E) :
    Continuous (fun a => midSamples n (fun x => E (U a H x))) := by
  have ht : H ∈ Icc 0 H := right_mem_Icc.mpr hH
  have hi (a : X) := (h.1 a H ht).1
  apply continuous_pi
  intro i
  unfold midSamples midMean
  refine Continuous.const_smul (g := fun a => ∫ x in midCell (n+1) i.val, E (U a H x))
    ?_ (2*((n+1 : ℕ) : ℝ))
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hk : 0 < (K : ℝ) + 1 := by positivity
  filter_upwards [h.2 a _ (div_pos hε hk)] with z hz
  refine (observable_integral_dist (hi z) (hi a)
    (midCell_subset (by omega : 2 ≤ n+1) i.isLt) hE).trans_lt ?_
  have hn' : 0 ≤ l1 1 (U z H) (U a H) := integral_nonneg fun _ => norm_nonneg _
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hn').trans_lt
    ((lt_div_iff₀' hk).mp (hz H ht))

end Glass
