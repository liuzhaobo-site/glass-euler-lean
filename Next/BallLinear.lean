import Paper.Defs.Euler
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue

open scoped NNReal
namespace Glass

/-- On a state ball the derivative oscillation controls the two-point
remainder with the very same constant. -/
theorem ball_linear {f : State → State} {u : State} {R : ℝ} {c : ℝ≥0}
    (h : ∀ x ∈ Metric.ball u R, DifferentiableAt ℝ f x ∧
      ‖fderiv ℝ f x - fderiv ℝ f u‖ ≤ (c : ℝ)) :
    ApproximatesLinearOn f (fderiv ℝ f u) (Metric.ball u R) c := by
  intro x hx y hy
  exact (convex_ball u R).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (h z hz).1) (fun z hz => (h z hz).2) hy hx

end Glass
