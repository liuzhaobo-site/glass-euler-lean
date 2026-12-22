import Next.TiltDeviation

/-! §6.2. Both arguments and values of the change to tilted time
are ordered as (time, position). -/
noncomputable section
open scoped ContDiff
namespace Glass.Tilt

def shift (d : ℝ) (p : Plane) : Plane := (p.1 - (4+d*(1-p.2)),p.2)

theorem shift_smooth (d : ℝ) : ContDiff ℝ ∞ (shift d) := by
  unfold shift
  fun_prop

private theorem shift_deriv (d : ℝ) (p v : Plane) :
    fderiv ℝ (shift d) p v = (v.1+d*v.2,v.2) := by
  have ht : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hx : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h := (ht.sub (((hx.const_sub 1).const_mul d).const_add 4)).prodMk hx
  refine (DFunLike.congr_fun h.fderiv v).trans ?_
  change (v.1 - d * (-v.2), v.2) = _
  rw [mul_neg,sub_neg_eq_add]

theorem shift_time (d : ℝ) (p : Plane) : fderiv ℝ (shift d) p (1,0) = (1,0) := by
  simp [shift_deriv]

theorem shift_space (d : ℝ) (p : Plane) :
    fderiv ℝ (shift d) p (0,1) = (0,1) + d • ((1,0) : Plane) := by
  rw [shift_deriv]
  ext <;> simp

end Glass.Tilt
