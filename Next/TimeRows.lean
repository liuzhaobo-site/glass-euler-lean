import Next.TiltPressure

/-! §6.2. Pointwise first derivative bounds from the two invariant time derivatives. -/
open Real Set
namespace Glass.Tilt

variable {γ x u : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ}

theorem AcousticAt.time_bounds (hg : 1 < γ) (he : AcousticAt γ q v S (x,u)) {B : ℝ}
    (hi : ∀ i, deriv (fun y => Z γ q v S i (x,y)) u ∈ Icc (-B) 0) :
    |deriv (fun y => v (y,x)) u| ≤ B ∧
    |deriv (fun y => exp (q (y,x))) u| ≤ B * sound γ q S (x,u) ∧
    |deriv (fun y => exp (q (u,y))) x| ≤ B ∧
    |deriv (fun y => v (u,y)) x| ≤ B / sound γ q S (x,u) := by
  have hp := hi true
  have hm := hi false
  rw [he.z_deriv hg] at hp hm
  simp only [orientation,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_one_mul,neg_div] at hp hm
  have hc : 0 < sound γ q S (x,u) := acousticC_pos hg _ _
  have hv : |deriv (fun y => v (y,x)) u| ≤ B := by
    rw [abs_le]
    constructor <;> linarith only [hp.1,hp.2,hm.1,hm.2]
  have ht : |deriv (fun y => exp (q (y,x))) u / sound γ q S (x,u)| ≤ B := by
    rw [abs_le]
    constructor <;> linarith only [hp.1,hp.2,hm.1,hm.2]
  rw [abs_div,abs_of_pos hc] at ht
  refine ⟨hv,(div_le_iff₀ hc).mp ht,?_,?_⟩
  · have hx : deriv (fun y => exp (q (u,y))) x = -deriv (fun y => v (y,x)) u :=
      he.2.2.2.1
    rwa [hx,abs_neg]
  · have hx : deriv (fun y => v (u,y)) x =
        -deriv (fun y => exp (q (y,x))) u / sound γ q S (x,u)^2 := he.2.2.2.2
    rw [hx,abs_div,abs_neg,abs_of_pos (pow_pos hc 2),sq,← div_div]
    exact div_le_div_of_nonneg_right ht hc.le

end Glass.Tilt
