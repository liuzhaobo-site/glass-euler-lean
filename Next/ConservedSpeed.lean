import Next.ClassicalRegion
import Next.AcousticSolves

open Real
namespace Glass.Tilt

private theorem triple_bound (a b c : ℝ) :
    ‖triple a b c‖ ≤ |a| + |b| + |c| := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  change a^2 + b^2 + c^2 ≤ (|a| + |b| + |c|)^2
  rw [← sq_abs a,← sq_abs b,← sq_abs c]
  linarith only [mul_nonneg (abs_nonneg a) (abs_nonneg b),
    mul_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg b)) (abs_nonneg c)]

/-- The Euler equation bounds the time derivative of the conserved state
by a spatial pressure derivative, without differentiating entropy in space. -/
theorem conserved_speed {γ : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ} {x t : ℝ}
    (hg : 1 < γ) (h : SmoothAt γ q v S (x,t)) (hv : ContDiffAt ℝ 1 v (t,x))
    (hP : |deriv (fun y => v (t,y)) x| ≤ deriv (fun y => exp (q (t,y))) x) :
    ‖deriv (fun u => gasState γ (q (u,x)) (v (u,x)) (S x)) t‖ ≤
      (2+|v (t,x)|+exp (q (t,x)))*deriv (fun y => exp (q (t,y))) x := by
  have dx (f : Plane → ℝ) (hf : ContDiffAt ℝ 1 f (t,x)) :
      DifferentiableAt ℝ (fun y => f (t,y)) x :=
    (hf.differentiableAt_one.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).differentiableAt
  have hq := (dx q h.2.1).hasDerivAt
  have hflux := (flux_curve_deriv hg hq (dx v hv).hasDerivAt S).deriv
  have he := eq_neg_of_add_eq_zero_left (h.1.euler hg)
  rw [he,norm_neg,hflux,← hq.exp.deriv]
  refine (triple_bound _ _ _).trans ?_
  have hp := (abs_nonneg _).trans hP
  rw [abs_neg,abs_of_nonneg hp]
  refine (add_le_add le_rfl (abs_add_le _ _)).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_pos (exp_pos _)]
  linarith only [hP,mul_le_mul_of_nonneg_left hP (exp_pos (q (t,x))).le]

end Glass.Tilt
