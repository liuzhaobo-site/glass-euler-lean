import Paper.Sections.LieDefs

/-! §7.1. Relative state matrices for signed shocks, using the pressure,
velocity and entropy jump laws of §3.1. -/
noncomputable section
open Real
namespace Glass
variable {γ ε : ℝ}

theorem triGroup_product (h t s k w r : ℝ) :
    triGroup h t s * triGroup k w r = triGroup (h*k) (h*w+t) (s*r) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triGroup,Matrix.mul_apply,Fin.sum_univ_succ]

theorem triGroup_identity : triGroup 1 0 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triGroup]

theorem triGroup_rightInverse {h t s : ℝ} (hh : h ≠ 0) (hs : s ≠ 0) :
    triGroup h t s * triGroup h⁻¹ (-t/h) s⁻¹ = 1 := by
  rw [triGroup_product,mul_inv_cancel₀ hh,mul_inv_cancel₀ hs,mul_div_cancel₀ _ hh,
    neg_add_cancel,triGroup_identity]

theorem gasMatrix_isUnit (γ q v S : ℝ) : IsUnit (gasMatrix γ q v S) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  exact Matrix.isUnit_det_of_right_inverse
    (triGroup_rightInverse (t := √γ*v) (show gasH γ q S ≠ 0 from (exp_pos _).ne')
      (exp_pos S).ne')

theorem gasMatrix_inv (γ q v S : ℝ) :
    (gasMatrix γ q v S)⁻¹ =
      triGroup (gasH γ q S)⁻¹ (-(√γ*v)/gasH γ q S) (exp S)⁻¹ :=
  Matrix.inv_eq_right_inv (triGroup_rightInverse (exp_pos _).ne' (exp_pos _).ne')

theorem gasLogH_exp (hg : 1 < γ) (b : ℝ) :
    Real.exp (gasLogH γ b) = Real.exp b * chi γ (-b) / chi γ b := by
  have hγ := zero_lt_one.trans hg
  have he : gasLogH γ b = b + log (chi γ (-b) / chi γ b) := by
    unfold gasLogH alpha beta jump
    field_simp
    ring
  rw [he, exp_add, exp_log (div_pos (chi_pos hg _) (chi_pos hg _)),mul_div_assoc]

theorem gasLogH_odd (hg : 1 < γ) (b : ℝ) :
    gasLogH γ (-b) = -gasLogH γ b := by
  rw [gasLogH, gasLogH, jump_neg hg]
  ring

private theorem relative_velocity (hg : 1 < γ) (he : ε^2 = 1) (q v S b : ℝ) :
    gasH γ q S * (ε * (exp b - 1) / chi γ b) + √γ * v =
      √γ * (v + (exp (q+b)-exp q)/(ε * acousticC γ q S * chi γ b)) := by
  have hc := acousticC_pos hg q S
  have hk := chi_pos hg b
  have he' : ε ≠ 0 := by intro h; simp [h] at he
  rw [exp_add,mul_add,add_comm]
  congr 1
  field_simp
  rw [he]
  linear_combination (exp b - 1) * gasH_mul_c γ q S

/-- The right factor is independent of every incoming state coordinate. -/
theorem gasMatrix_shock (hg : 1 < γ) (he : ε^2 = 1) (q v S m : ℝ) :
    let b := -ε*m
    gasMatrix γ q v S * shockRelative γ ε m =
      gasMatrix γ (q+b) (v + (exp (q+b)-exp q)/(ε * acousticC γ q S * chi γ b))
        (S + jump γ b) := by
  let b := -ε*m
  have h : gasH γ q S * exp (gasLogH γ b) = gasH γ (q+b) (S + jump γ b) := by
    rw [gasH, gasH, gasLogH, ← exp_add]
    congr 1
    ring
  dsimp only [gasMatrix, shockRelative]
  rw [triGroup_product, relative_velocity hg he, ← exp_add,h]

theorem shock_relative (hg : 1 < γ) (he : ε^2 = 1) (q v S m : ℝ) :
    let b := -ε*m
    (gasMatrix γ q v S)⁻¹ *
      gasMatrix γ (q+b) (v + (exp (q+b)-exp q)/(ε * acousticC γ q S * chi γ b))
        (S + jump γ b) = shockRelative γ ε m := by
  dsimp only
  rw [← gasMatrix_shock hg he q v S m, ← mul_assoc, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (gasMatrix_isUnit γ q v S)), one_mul]

theorem shockRelative_cancel (hg : 1 < γ) (ε m : ℝ) :
    shockRelative γ ε m * shockRelative γ ε (-m) = 1 := by
  let b := -ε*m
  have h : exp (gasLogH γ b) * (ε * (exp (-b) - 1) / chi γ (-b)) +
      ε * (exp b - 1) / chi γ b = 0 := by
    have hc := chi_pos hg b
    have hk := chi_pos hg (-b)
    have hb := exp_pos b
    rw [gasLogH_exp hg,exp_neg]
    field_simp
    ring
  dsimp only [shockRelative]
  rw [mul_neg,triGroup_product, h, gasLogH_odd hg, jump_neg hg,exp_neg,exp_neg,
    mul_inv_cancel₀ (exp_pos _).ne',mul_inv_cancel₀ (exp_pos _).ne',triGroup_identity]

theorem shockRelative_isUnit (hg : 1 < γ) (ε m : ℝ) : IsUnit (shockRelative γ ε m) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (shockRelative_cancel hg ε m))

theorem shockRelative_neg (hg : 1 < γ) (ε m : ℝ) :
    shockRelative γ ε (-m) = (shockRelative γ ε m)⁻¹ :=
  (Matrix.inv_eq_right_inv (shockRelative_cancel hg ε m)).symm

end Glass
