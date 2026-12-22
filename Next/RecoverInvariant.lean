import Next.TiltRiemann

open Real
namespace Glass.Tilt

variable {γ ε x : ℝ}

/-- Subtract the invariant for a comparison velocity with the cancelling slope. -/
theorem recover_invariant (hg : 1 < γ) {q v S : ℝ → ℝ} {q' v' S' : ℝ}
    (hq : HasDerivAt q q' x) (hv : HasDerivAt v v' x) (hS : HasDerivAt S S' x)
    (hz : HasDerivAt (fun y => zInvariant γ ε (q y) (v y) (S y))
      (beta γ*S'/2*(zInvariant γ ε (q x) (v x) (S x) -
        zInvariant γ (-ε) (q x) (v x) (S x))) x) :
    v' + ε*exp (q x)*q'/acousticC γ (q x) (S x) = 0 := by
  let a := ε*exp (q x)*q'/acousticC γ (q x) (S x)
  have hw : HasDerivAt (fun y : ℝ => -a * y) (-a) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (-a)
  have hwz := tilt_riemann (ε := ε) hg hq hw hS (neg_add_cancel a)
  have hd : HasDerivAt (fun y => v y - -a * y) 0 x := by
    convert hz.sub hwz using 1
    · ext y
      simp only [Pi.sub_apply, zInvariant, add_sub_add_right_eq_sub]
    · simp only [zInvariant, add_sub_add_left_eq_sub, sub_self]
  exact (sub_neg_eq_add v' a).symm.trans ((hv.sub hw).unique hd)

end Glass.Tilt
