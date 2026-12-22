import Next.TiltInitial

/-! §6.2. A common lower bound for both invariant time derivatives
on the tilted trace, using the margin between the two slopes. -/
open Real Set
namespace Glass.Tilt

private theorem initial_bound {d r c ε W P V B : ℝ} (hc : 0 < c)
    (hr : 1/c < r) (hrd : r < d) (hi : ε = -1 ∨ ε = 1)
    (hsign : |P|/c ≤ V) (hb : V ≤ B)
    (he : (-d - ε/c) * W = V + ε*P/c) (hw : W ≤ 0) :
    -(2*B)/(d-r) ≤ W := by
  have hden : -d - ε/c ≤ -(d-r) := by
    rcases hi with rfl | rfl
    · rw [neg_div]
      linarith only [hr]
    · linarith only [hr,one_div_pos.mpr hc]
  have hP : ε*P/c ≤ V := by
    apply (le_abs_self _).trans
    have hε : |ε| = 1 := by rcases hi with rfl | rfl <;> norm_num
    rwa [abs_div,abs_mul,hε,one_mul,abs_of_pos hc]
  have h := mul_le_mul_of_nonpos_right hden hw
  rw [he] at h
  apply (div_le_iff₀ (sub_pos.mpr hrd)).mpr
  linarith only [h,hP,hb]

variable {γ a t d x : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ}

theorem initial_lower (hg : 1 < γ) (hd : 0 < d)
    (he : AcousticAt γ q v S (x,t-d*(x-a)))
    (hc : 1 / sound γ q S (x,t-d*(x-a)) < d)
    (hsign : |deriv (fun y => exp (q (t-d*(y-a),y))) x| / sound γ q S (x,t-d*(x-a))
      ≤ deriv (fun y => v (t-d*(y-a),y)) x)
    {r B : ℝ} (hr : 1 / sound γ q S (x,t-d*(x-a)) < r) (hrd : r < d)
    (hb : deriv (fun y => v (t-d*(y-a),y)) x ≤ B) (i : Bool) :
    deriv (fun y => Z γ q v S i (x,y)) (t-d*(x-a)) ∈ Icc (-(2*B)/(d-r)) 0 := by
  let Γ := fun y : ℝ => t-d*(y-a)
  have hΓ : HasDerivAt Γ (-1/(1/d)) x := by
    simpa only [one_div,neg_div,inv_inv,mul_one,one_mul] using
      ((((hasDerivAt_id' x).sub_const a).const_mul d).const_sub t)
  have hpos : 0 < sound γ q S (x,Γ x) := acousticC_pos hg _ _
  have hsc : 1/d < sound γ q S (x,Γ x) := by
    rw [div_lt_iff₀ hd,mul_comm]
    exact (div_lt_iff₀ hpos).mp hc
  have hi : orientation i = -1 ∨ orientation i = 1 := by cases i <;> simp [orientation]
  obtain ⟨h,w⟩ := trace_time_invariant hg (one_div_pos.mpr hd) hΓ (q := q) (v := v)
    (S := S x) he.1 he.2.1 rfl hsc he.2.2.2.1 he.2.2.2.2 hsign hi
  rw [show -1/(1/d) = -d by simp [one_div]] at h
  exact ⟨initial_bound hpos hr hrd hi hsign hb h w,w⟩

end Glass.Tilt
