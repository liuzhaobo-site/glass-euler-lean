import Next.TiltShift

open Real
namespace Glass.Tilt

theorem partial_norm {f : Plane → ℝ} {t x A B : ℝ} (hf : DifferentiableAt ℝ f (t,x))
    (ht : |deriv (fun y => f (y,x)) t| ≤ A)
    (hx : |deriv (fun y => f (t,y)) x| ≤ B) :
    ‖fderiv ℝ f (t,x)‖ ≤ A+B := by
  have ha : 0 ≤ A := (abs_nonneg _).trans ht
  have hb : 0 ≤ B := (abs_nonneg _).trans hx
  have ht' := (hf.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).deriv
  have hx' := (hf.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).deriv
  let D := fderiv ℝ f (t,x)
  have h₁ : ‖D (1,0)‖ ≤ A := by
    rw [Real.norm_eq_abs]
    exact (congrArg abs ht').symm.le.trans ht
  have h₂ : ‖D (0,1)‖ ≤ B := by
    rw [Real.norm_eq_abs]
    exact (congrArg abs hx').symm.le.trans hx
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg ha hb)
  intro z
  have hz : D z = z.1 • D (1,0) + z.2 • D (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  change ‖D z‖ ≤ _
  rw [hz,add_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,mul_comm A,mul_comm B]
  exact add_le_add (mul_le_mul (by rw [Prod.norm_def]; exact le_max_left _ _) h₁
    (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (by rw [Prod.norm_def]; exact le_max_right _ _) h₂
      (norm_nonneg _) (norm_nonneg _))

end Glass.Tilt
