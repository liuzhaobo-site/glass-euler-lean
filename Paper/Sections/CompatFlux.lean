import Paper.Sections.StateInverse
import Paper.Sections.Compatibility
import Paper.Sections.Mixing
import Paper.Sections.MatrixDiff

/-! §9.3. The strong defect at a point of differentiability. The label
speeds are scalar parameters when differentiating in the state matrix. -/
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] {s x γ : ℝ} {Z Φ : ℝ → ℝ → GasMatrix}

theorem compat_flux_general (q c : ι → ℝ) (R : ι → GasMatrix)
    (hu : IsUnit (Z s x)) (ht : DifferentiableAt ℝ (fun t => Z t x) s)
    (hx : HasDerivAt (Z s) (Z s x * mixR q R) x) (hΦ : Φ s x = mixPhi q c R)
    {P G : GasMatrix → State} (hp : DifferentiableAt ℝ P (Z s x))
    (hg : DifferentiableAt ℝ G (Z s x)) :
    deriv (fun t => P (Z t x)) s - deriv (fun y => G (Z s y)) x =
      fderiv ℝ P (Z s x) (compatError Z Φ s x * Z s x) -
      ∑ l, q l • fderiv ℝ (fun M => G M + c l • P M) (Z s x) (Z s x * R l) := by
  have he : compatError Z Φ s x * Z s x = matrixTime Z s x + Z s x * mixPhi q c R := by
    rw [compatError,mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      mul_one,hΦ]
  have htime : deriv (fun t => P (Z t x)) s = fderiv ℝ P (Z s x) (matrixTime Z s x) :=
    (hp.hasFDerivAt.comp_hasDerivAt s ht.hasDerivAt).deriv
  have hspace : deriv (fun y => G (Z s y)) x = fderiv ℝ G (Z s x) (Z s x * mixR q R) :=
    (hg.hasFDerivAt.comp_hasDerivAt x hx).deriv
  have hsum (l : ι) : fderiv ℝ (fun M => G M + c l • P M) (Z s x) =
      fderiv ℝ G (Z s x) + c l • fderiv ℝ P (Z s x) :=
    (hg.hasFDerivAt.add (hp.hasFDerivAt.const_smul (c l))).fderiv
  rw [he,htime,hspace]
  simp only [hsum,mixPhi,mixR,Finset.mul_sum,mul_smul_comm,map_add,map_sum,map_smul,
    add_apply,smul_apply,smul_add,smul_smul,
    Finset.sum_add_distrib,mul_comm (c _) (q _)]
  abel

theorem compat_flux (hg : 1 < γ) (q c : ι → ℝ) (R : ι → GasMatrix)
    (hu : IsUnit (Z s x)) (hh : Z s x 0 0 ≠ 0) (hw : Z s x 2 2 ≠ 0)
    (ht : DifferentiableAt ℝ (fun t => Z t x) s)
    (hx : HasDerivAt (Z s) (Z s x * mixR q R) x) (hΦ : Φ s x = mixPhi q c R) :
    deriv (fun t => stateMatrixInverse γ (Z t x)) s -
      deriv (fun y => flux γ (stateMatrixInverse γ (Z s y))) x =
      fderiv ℝ (stateMatrixInverse γ) (Z s x) (compatError Z Φ s x * Z s x) -
      ∑ l, q l • fderiv ℝ (fun M => flux γ (stateMatrixInverse γ M) + c l • stateMatrixInverse γ M)
        (Z s x) (Z s x * R l) := by
  have hp := (stateMatrixInverse_smooth γ hh hw).differentiableAt (by simp)
  have hf : Physical γ (stateMatrixInverse γ (Z s x)) := gasState_physical hg _ _ _
  exact compat_flux_general q c R hu ht hx hΦ hp ((flux_diff hf).comp _ hp)

theorem compat_flux_profile {U : Path} (hg : 1 < γ) (q c : ι → ℝ) (R : ι → GasMatrix)
    (hz : ∀ t y, Z t y = stateMatrix γ (U t y)) (hp : ∀ t y, Physical γ (U t y))
    (ht : DifferentiableAt ℝ (fun t => Z t x) s)
    (hx : HasDerivAt (Z s) (Z s x * mixR q R) x) (hΦ : Φ s x = mixPhi q c R) :
    deriv (fun t => U t x) s - deriv (fun y => flux γ (U s y)) x =
      fderiv ℝ (stateMatrixInverse γ) (Z s x) (compatError Z Φ s x * Z s x) -
      ∑ l, q l • fderiv ℝ (fun M => flux γ (stateMatrixInverse γ M) + c l • stateMatrixInverse γ M)
        (Z s x) (Z s x * R l) := by
  have he (t y : ℝ) : stateMatrixInverse γ (Z t y) = U t y := by
    rw [hz,stateMatrixInverse_left hg (hp t y)]
  have hu : IsUnit (Z s x) := by rw [hz]; exact gasMatrix_isUnit _ _ _ _
  have hh : Z s x 0 0 ≠ 0 := by rw [hz]; exact (Real.exp_pos _).ne'
  have hw : Z s x 2 2 ≠ 0 := by rw [hz]; exact (Real.exp_pos _).ne'
  simpa only [he] using compat_flux hg q c R hu hh hw ht hx hΦ

theorem stateMatrixInverse_gasMatrix (hg : 1 < γ) (q v S : ℝ) :
    stateMatrixInverse γ (gasMatrix γ q v S) = gasState γ q v S := by
  have he : stateMatrix γ (gasState γ q v S) = gasMatrix γ q v S := by
    rw [stateMatrix, gasState_pressure hg, Real.log_exp, gasState_entropy hg]
    rfl
  rw [← he, stateMatrixInverse_left hg (gasState_physical hg q v S)]

/-- Push a gas-matrix tangent through the frozen-speed flux. -/
theorem frozen_flux_tangent (hg : 1 < γ) (q v S a b d c : ℝ) :
    let W := gasTangent γ q v S a b d
    let P := gasMatrix γ q v S
    fderiv ℝ (fun M => flux γ (stateMatrixInverse γ M) + c • stateMatrixInverse γ M)
      P (P * gasGenerator γ a d (Real.sqrt γ*b/gasH γ q S)) =
        fderiv ℝ (flux γ) (gasState γ q v S) W + c • W := by
  intro W P
  let A := fun r => gasMatrix γ (q+a*r) (v+b*r) (S+d*r)
  let U := fun r => gasState γ (q+a*r) (v+b*r) (S+d*r)
  let H := fun M => flux γ (stateMatrixInverse γ M) + c • stateMatrixInverse γ M
  have h (z w : ℝ) : HasDerivAt (fun r => z+w*r) w 0 :=
    (hasDerivAt_const_mul w).const_add z
  have hA : HasDerivAt A (P * gasGenerator γ a d (Real.sqrt γ*b/gasH γ q S)) 0 := by
    simpa only [mul_zero, add_zero] using gas_matrix_deriv γ (h q a) (h v b) (h S d)
  have hU : HasDerivAt U W 0 := by
    simpa only [mul_zero,add_zero] using gasState_deriv (h q a) (h v b) (h S d) γ
  have hd : DifferentiableAt ℝ (stateMatrixInverse γ) P :=
    (stateMatrixInverse_smooth γ (Z := P) (Real.exp_pos _).ne' (Real.exp_pos _).ne').differentiableAt
      (by simp)
  have hp : Physical γ (stateMatrixInverse γ P) := gasState_physical hg _ _ _
  have hH : DifferentiableAt ℝ H P :=
    ((flux_diff hp).comp P hd).add (hd.const_smul c)
  have hcomp := hH.hasFDerivAt.comp_hasDerivAt_of_eq 0 hA
    (show P = A 0 by simp [A,P])
  have hu := (flux_diff (gasState_physical hg q v S)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hU
    (show gasState γ q v S = U 0 by simp [U])
  have he : H ∘ A = (flux γ ∘ U) + c • U := by
    funext r
    simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,A,H,U,stateMatrixInverse_gasMatrix hg]
  rw [he] at hcomp
  exact hcomp.unique (hu.add (hU.const_smul c))

theorem stationary_flux_zero (hg : 1 < γ) (q v S : ℝ) :
    let P := gasMatrix γ q v S
    fderiv ℝ (fun M => flux γ (stateMatrixInverse γ M) + (0:ℝ) • stateMatrixInverse γ M)
      P (P * gasGenerator γ 0 (-1) 0) = 0 := by
  intro P
  have he : gasGenerator γ 0 (-1) 0 = -gasGenerator γ 0 1 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gasGenerator,triLie]
  have h := frozen_flux_tangent hg q v S 0 0 1 0
  dsimp only at h
  rw [mul_zero,zero_div,(contact_eigen hg q v S).2,zero_smul,add_zero] at h
  rw [he,mul_neg,map_neg,h,neg_zero]

theorem ordinary_d_flux_zero (hg : 1 < γ) (q v S : ℝ) :
    let P := gasMatrix γ q v S
    fderiv ℝ (fun M => flux γ (stateMatrixInverse γ M) +
      (-acousticC γ q S) • stateMatrixInverse γ M)
      P (P * gasGenerator γ (-1) 0 (-1)) = 0 := by
  intro P
  have he : gasGenerator γ (-1) 0 (-1) = -gasGenerator γ 1 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gasGenerator,triLie]
  have h := frozen_flux_tangent hg q v S 1 (Real.exp q / acousticC γ q S) 0 (-acousticC γ q S)
  dsimp only at h
  have hγ := (Real.sqrt_pos.2 (zero_lt_one.trans hg)).ne'
  have hH : gasH γ q S ≠ 0 := (Real.exp_pos _).ne'
  rw [(acoustic_eigen hg (by norm_num : (1:ℝ)^2 = 1) q v S).2,one_mul,neg_smul,
    add_neg_cancel,pressure_div_c hg,mul_div_cancel₀ _ hγ,div_self hH] at h
  rw [he,mul_neg,map_neg,h,neg_zero]

end Glass
