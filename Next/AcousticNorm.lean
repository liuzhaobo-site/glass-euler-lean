import Next.PartialNorm
import Next.TiltCompare
import Next.TimeRows

open Real Set
namespace Glass.Tilt
variable {γ x t A M : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ}

theorem AcousticAt.op_bounds (hg : 1 < γ) (he : AcousticAt γ q v S (x,t))
    (hA : 0 ≤ A) (hM : 0 < M) (hc : sound γ q S (x,t) ≤ M)
    (hc' : 1 / sound γ q S (x,t) ≤ M) (hp : 1 / exp (q (t,x)) ≤ M)
    (hi : ∀ i, deriv (fun y => Z γ q v S i (x,y)) t ∈ Icc (-A) 0) :
    ‖fderiv ℝ q (t,x)‖ ≤ M*(A*M+A) ∧ ‖fderiv ℝ v (t,x)‖ ≤ A+A*M := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he.time_bounds hg hi
  have ht : ‖fderiv ℝ (fun z => exp (q z)) (t,x)‖ ≤ A*M+A :=
    partial_norm (f := fun z => exp (q z)) (t := t) (x := x) he.1.exp
      (h₂.trans (mul_le_mul_of_nonneg_left hc hA)) h₃
  constructor
  · rw [he.1.hasFDerivAt.exp.fderiv,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at ht
    have h := mul_le_mul hp ht (by positivity) hM.le
    rwa [← mul_assoc, one_div, inv_mul_cancel₀ (exp_pos _).ne', one_mul] at h
  · apply partial_norm he.2.1 h₁
    rw [div_eq_mul_one_div] at h₄
    exact h₄.trans (mul_le_mul_of_nonneg_left hc' hA)

end Glass.Tilt
