import Paper.Sections.LieDefs
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The exponential in the triangular matrix coordinates of §7.
Nonzero diagonal parameter is handled by conjugation, and the shear at
zero by the terminating exponential series of a square-zero matrix. -/
noncomputable section
namespace Glass

private theorem exp_tri_diag (r s : ℝ) :
    NormedSpace.exp (triLie r 0 s) = triGroup (Real.exp r) 0 (Real.exp s) := by
  have hd : triLie r 0 s = Matrix.diagonal ![r,0,s] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [triLie]
  rw [hd,Matrix.exp_diagonal,Pi.exp_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [triGroup,← Real.exp_eq_exp_ℝ]

private theorem exp_shear (t : ℝ) :
    NormedSpace.exp (triLie 0 t 0) = 1 + triLie 0 t 0 := by
  have hz : triLie 0 t 0 ^ 2 = 0 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [triLie,Matrix.mul_apply,Fin.sum_univ_succ]
  simp only [NormedSpace.exp_eq_tsum_rat]
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn
    rw [Finset.mem_range,not_lt] at hn
    rw [pow_eq_zero_of_le hn hz,smul_zero]

private theorem shear_inv (t : ℝ) : triGroup 1 t 1 * triGroup 1 (-t) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [triGroup,Matrix.mul_apply,Fin.sum_univ_succ]

private def shear (t : ℝ) : GasMatrixˣ :=
  ⟨triGroup 1 t 1,triGroup 1 (-t) 1,shear_inv t,by simpa using shear_inv (-t)⟩

private theorem conjugate_lie (r t s : ℝ) :
    (shear (-t) : GasMatrix) * triLie r 0 s * ↑(shear (-t))⁻¹ = triLie r (t*r) s := by
  change triGroup 1 (-t) 1 * triLie r 0 s * triGroup 1 (- -t) 1 = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [triGroup,triLie,Matrix.mul_apply,Fin.sum_univ_succ,mul_comm]

private theorem conjugate_group (r t s : ℝ) :
    (shear (-t) : GasMatrix) * triGroup r 0 s * ↑(shear (-t))⁻¹ =
      triGroup r (t*(r-1)) s := by
  change triGroup 1 (-t) 1 * triGroup r 0 s * triGroup 1 (- -t) 1 = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [triGroup,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

private theorem exp_tri_zero (t s : ℝ) :
    NormedSpace.exp (triLie 0 t s) = triGroup 1 t (Real.exp s) := by
  have ha : triLie 0 t s = triLie 0 0 s + triLie 0 t 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [triLie]
  have hc : Commute (triLie 0 0 s) (triLie 0 t 0) := by
    unfold Commute SemiconjBy
    ext i j
    fin_cases i <;> fin_cases j <;> simp [triLie,Matrix.mul_apply,Fin.sum_univ_succ]
  rw [ha,Matrix.exp_add_of_commute _ _ hc,exp_tri_diag,exp_shear]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [triGroup,triLie,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

private theorem rel_mul (r : ℝ) : r * exprelG r = Real.exp r - 1 := by
  simpa only [sub_zero,smul_eq_mul,Real.exp_zero,exprelG] using sub_smul_dslope Real.exp 0 r

theorem tri_exp (r t s : ℝ) :
    NormedSpace.exp (triLie r t s) =
      triGroup (Real.exp r) (t * exprelG r) (Real.exp s) := by
  by_cases hr : r = 0
  · subst r
    simpa [exprelG,Real.deriv_exp] using exp_tri_zero t s
  have h := Matrix.exp_units_conj (shear (-(t/r))) (triLie r 0 s)
  rwa [conjugate_lie,div_mul_cancel₀ _ hr,exp_tri_diag,conjugate_group,← rel_mul,
    ← mul_assoc,div_mul_cancel₀ _ hr] at h

theorem tri_exp_inj {r t s r' t' s' : ℝ}
    (h : NormedSpace.exp (triLie r t s) = NormedSpace.exp (triLie r' t' s')) :
    r = r' ∧ t = t' ∧ s = s' := by
  rw [tri_exp,tri_exp] at h
  have he : Real.exp r = Real.exp r' := congrArg (fun M : GasMatrix => M 0 0) h
  have hs : Real.exp s = Real.exp s' := congrArg (fun M : GasMatrix => M 2 2) h
  have ht : t * exprelG r = t' * exprelG r' := congrArg (fun M : GasMatrix => M 0 1) h
  have hr := Real.exp_injective he
  rw [← hr] at ht
  refine ⟨hr,mul_right_cancel₀ ?_ ht,Real.exp_injective hs⟩
  intro hz
  have he' := rel_mul r
  rw [hz,mul_zero] at he'
  have hr0 : r = 0 := Real.exp_injective ((sub_eq_zero.mp he'.symm).trans Real.exp_zero.symm)
  simp [exprelG,hr0,Real.deriv_exp] at hz

end Glass
