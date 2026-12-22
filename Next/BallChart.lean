import Paper.Defs.Euler
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-! §6.2. Explicit target radius for a chart in the conserved coordinates. -/
open Metric
open scoped NNReal
namespace Glass

theorem ball_chart {f : State → State} {u : State} {A : State ≃L[ℝ] State}
    {c : ℝ≥0} {r R : ℝ} (hr : 0 < r) (hr' : r < R)
    (hf : ApproximatesLinearOn f (A : State →L[ℝ] State) (ball u R) c)
    (hc : c < ‖(A.symm : State →L[ℝ] State)‖₊⁻¹) :
    ∃ e : OpenPartialHomeomorph State State,
      (∀ x, e x = f x) ∧ e.source = ball u R ∧
      closedBall (f u) (((‖(A.symm : State →L[ℝ] State)‖₊⁻¹ - c : ℝ≥0) : ℝ) * r) ⊆
        e.target := by
  refine ⟨hf.toOpenPartialHomeomorph f (ball u R) (Or.inr hc) isOpen_ball,
    fun _ => rfl, rfl, ?_⟩
  rw [NNReal.coe_sub hc.le, NNReal.coe_inv]
  exact hf.closedBall_subset_target (Or.inr hc) isOpen_ball hr.le (closedBall_subset_ball hr')

end Glass
