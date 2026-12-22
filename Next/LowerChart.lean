import Next.BallChart
import Next.BallLinear
import Next.TiltLocalInverse

open Metric Set Filter
open scoped NNReal Topology
namespace Glass

theorem lower_chart {f : State → State} {u : State} {K b r : ℝ}
    (hK : 0 < K) (hb : 0 < b) (hr : 0 < r)
    (hi : Function.Injective (fderiv ℝ f u))
    (hl : ∀ w, ‖w‖ ≤ K/b * ‖fderiv ℝ f u w‖)
    (hd : ∀ x ∈ ball u (2*r), DifferentiableAt ℝ f x ∧
      ‖fderiv ℝ f x - fderiv ℝ f u‖ ≤ b/(2*K)) :
    ∃ e : OpenPartialHomeomorph State State, (∀ x, e x = f x) ∧
      e.source = ball u (2*r) ∧ closedBall (f u) (b/(2*K)*r) ⊆ e.target := by
  let A := (LinearEquiv.ofInjectiveEndo (fderiv ℝ f u).toLinearMap hi).toContinuousLinearEquiv
  let N := ‖(A.symm : State →L[ℝ] State)‖₊
  let c : ℝ≥0 := ⟨b/(2*K),by positivity⟩
  have hN : (N:ℝ) ≤ K/b := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    intro x
    have hl' : ‖A.symm x‖ ≤ K/b * ‖A (A.symm x)‖ := hl (A.symm x)
    rw [A.apply_symm_apply] at hl'
    exact hl'
  have hpos : 0 < (N:ℝ) := A.norm_symm_pos
  have hc : 0 < (c:ℝ) := by change 0 < b/(2*K); positivity
  have hcinv : 2*(c:ℝ) ≤ ↑(N⁻¹) := by
    rw [NNReal.coe_inv]
    calc
      2*(c:ℝ) = (K/b)⁻¹ := by change 2*(b/(2*K)) = _; field_simp
      _ ≤ _ := inv_anti₀ hpos hN
  have hc' : c < N⁻¹ := NNReal.coe_lt_coe.mp (by linarith only [hc,hcinv])
  obtain ⟨e,hf,he,ht⟩ := ball_chart (A := A) hr (by linarith : r < 2*r)
    (ball_linear (f := f) (c := c) hd) hc'
  refine ⟨e,hf,he,(closedBall_subset_closedBall ?_).trans ht⟩
  apply mul_le_mul_of_nonneg_right _ hr.le
  change (c:ℝ) ≤ ↑(N⁻¹ - c)
  rw [NNReal.coe_sub hc'.le]
  linarith only [hcinv]

end Glass
