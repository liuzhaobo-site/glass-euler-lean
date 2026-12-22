import Next.TiltDirections

/-! §6.2. Initial sign of each time derivative at the inclined trace.
Plane arguments of Z are (position, time), those of q and v are reversed. -/
open Real
namespace Glass.Tilt

variable {γ a t d x : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ}

theorem initial_sign (hg : 1 < γ) (hd : 0 < d)
    (he : AcousticAt γ q v S (x,t-d*(x-a)))
    (hc : 1 / sound γ q S (x,t-d*(x-a)) < d)
    (hsign : |deriv (fun y => exp (q (t-d*(y-a),y))) x| / sound γ q S (x,t-d*(x-a))
      ≤ deriv (fun y => v (t-d*(y-a),y)) x) (i : Bool) :
    deriv (fun y => Z γ q v S i (x,y)) (t-d*(x-a)) ≤ 0 := by
  let Γ := fun y : ℝ => t-d*(y-a)
  have hΓ : HasDerivAt Γ (-1/(1/d)) x := by
    simpa only [one_div,neg_div,inv_inv,mul_one,one_mul] using
      ((((hasDerivAt_id' x).sub_const a).const_mul d).const_sub t)
  have hpos : 0 < sound γ q S (x,Γ x) := acousticC_pos hg _ _
  have hsc : 1/d < sound γ q S (x,Γ x) := by
    rw [div_lt_iff₀ hd,mul_comm]
    exact (div_lt_iff₀ hpos).mp hc
  have hi : orientation i = -1 ∨ orientation i = 1 := by cases i <;> simp [orientation]
  exact (trace_time_invariant hg (one_div_pos.mpr hd) hΓ (q := q) (v := v)
    (S := S x) he.1 he.2.1 rfl hsc he.2.2.2.1 he.2.2.2.2 hsign hi).2

end Glass.Tilt
