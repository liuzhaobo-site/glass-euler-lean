import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue

namespace Glass.Tilt

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The first-order error estimate uses a single radius for all base points. -/
theorem uniform_taylor (f : E → F) (hf : ContDiff ℝ 1 f)
    (hu : UniformContinuous (fderiv ℝ f)) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y, ‖y-x‖ ≤ δ →
      ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ ε*‖y-x‖ := by
  obtain ⟨δ,hδ,hbound⟩ := Metric.uniformContinuous_iff_le.mp hu ε he
  refine ⟨δ,hδ,fun x y hy => ?_⟩
  refine (convex_closedBall x δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf.differentiable one_ne_zero z) ?_ (Metric.mem_closedBall_self hδ.le) ?_
  · intro z hz
    simpa only [dist_eq_norm_sub] using hbound (Metric.mem_closedBall.mp hz)
  · exact Metric.mem_closedBall.mpr (by rwa [dist_eq_norm_sub])

end Glass.Tilt
