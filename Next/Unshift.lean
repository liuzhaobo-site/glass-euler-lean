import Next.TiltShift

/-! §6.2. Return from tilted time to physical time, with operator
norm taken for the product norm on the (time, position) plane. -/
noncomputable section
namespace Glass.Tilt

def unshift (d : ℝ) (w : Plane) : Plane := (w.1 + (4+d*(1-w.2)), w.2)

theorem shift_unshift (d : ℝ) (w : Plane) : shift d (unshift d w) = w := by
  simp [shift,unshift]

theorem unshift_shift (d : ℝ) (p : Plane) : unshift d (shift d p) = p := by
  simp [shift,unshift]

theorem unshift_diff (d : ℝ) (p : Plane) : DifferentiableAt ℝ (unshift d) p := by
  unfold unshift
  fun_prop

theorem unshift_norm (d : ℝ) (p : Plane) : ‖fderiv ℝ (unshift d) p‖ ≤ 1 + |d| := by
  have ht : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hx : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h := (ht.add (((hx.const_sub 1).const_mul d).const_add 4)).prodMk hx
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  have hv : fderiv ℝ (unshift d) p v = (v.1 + d * (-v.2),v.2) :=
    DFunLike.congr_fun h.fderiv v
  rw [hv, Prod.norm_def, add_mul, one_mul]
  refine max_le ((norm_add_le _ _).trans (add_le_add (norm_fst_le v) ?_))
    ((norm_snd_le v).trans (le_add_of_nonneg_right (by positivity)))
  rw [norm_mul,norm_neg,Real.norm_eq_abs d]
  exact mul_le_mul_of_nonneg_left (norm_snd_le v) (abs_nonneg d)

end Glass.Tilt
