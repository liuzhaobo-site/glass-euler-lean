import Paper.Sections.CompatFlux
import Paper.Sections.ShockField
import Paper.Sections.Hugoniot
import Paper.Sections.RelativeFlux
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! §9.3. A principal group with the transverse correction removed.
The parameter ε is the forward Euler shock sign, so its reversed speed is negative ε
times the positive Hugoniot speed. The effective mass m is held fixed along the path. -/
noncomputable section
open Real MeasureTheory
open scoped Matrix.Norms.Operator ContDiff
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ ε : ℝ}

private theorem gas_rh_positive (hg : 1 < γ) (q v S b : ℝ) :
    let s := acousticC γ q S * chi γ b
    let u := gasState γ q v S
    let w := gasState γ (q+b) (v + (exp (q+b) - exp q) / s) (S+jump γ b)
    flux γ w - flux γ u = s • (w - u) := by
  have hp := gasState_physical hg q v S
  have hs : shockSpeed γ (gasState γ q v S) b = acousticC γ q S * chi γ b := by
    rw [shockSpeed, gasState_pressure hg, acousticC_eq hg]
    rfl
  have hw := gasState_surj hg (shockState_physical hg hp b)
  have hv : shockState γ (gasState γ q v S) b 1 =
      v + (exp (q+b) - exp q) / (acousticC γ q S * chi γ b) := by
    rw [shockState, hs, gasState_pressure hg, exp_add]
    rfl
  rw [shockState_pressure hg hp,shockState_entropy hg hp,gasState_pressure hg,
    gasState_entropy hg,← exp_add,log_exp,hv] at hw
  simpa only [hs,← hw] using shockState_rh hg hp b

theorem signed_gas_rh (hg : 1 < γ) (he : ε = -1 ∨ ε = 1) (q v S b : ℝ) :
    let s := ε * acousticC γ q S * chi γ b
    let u := gasState γ q v S
    let w := gasState γ (q+b) (v + (exp (q+b) - exp q) / s) (S+jump γ b)
    flux γ w - flux γ u = s • (w - u) := by
  rcases he with rfl | rfl
  · let s := acousticC γ q S * chi γ b
    let v' := v + (exp (q+b) - exp q) / (-s)
    have hr : RH γ s (gasTau γ q S) (-v) (exp q) (gasTau γ (q+b) (S+jump γ b))
        (-v') (exp (q+b)) := by
      have h : -v' = -v + (exp (q+b) - exp q) / s := by simp [v', div_neg, sub_eq_add_neg, add_comm]
      rw [h]
      exact rh_of_euler hg (exp_pos _) (exp_pos _) (gas_rh_positive hg q (-v) S b).symm
    have hf : RH γ (-s) (gasTau γ q S) v (exp q) (gasTau γ (q+b) (S+jump γ b))
        v' (exp (q+b)) := by
      obtain ⟨h₁,h₂,h₃⟩ := hr
      refine ⟨?_,?_,?_⟩
      · linear_combination -h₁
      · linear_combination h₂
      · linear_combination -h₃
    simp only [neg_mul,one_mul]
    exact euler_of_rh hg (exp_pos _) (exp_pos _) hf
  · simp only [one_mul]
    exact gas_rh_positive hg q v S b

def principalCurve (γ ε q v S m r : ℝ) : GasMatrix :=
  gasMatrix γ q v S * NormedSpace.exp (r • shockField γ ε m)

theorem principalCurve_deriv (γ ε q v S m r : ℝ) :
    HasDerivAt (principalCurve γ ε q v S m)
      (principalCurve γ ε q v S m r * shockField γ ε m) r := by
  unfold principalCurve
  rw [mul_assoc]
  exact (hasDerivAt_exp_smul_const (shockField γ ε m) r).const_mul (gasMatrix γ q v S)

theorem principalCurve_pos (γ ε q v S m r : ℝ) :
    0 < principalCurve γ ε q v S m r 0 0 ∧ 0 < principalCurve γ ε q v S m r 2 2 := by
  rw [principalCurve, shockField, gasGenerator, tri_scale, tri_exp, gasMatrix,triGroup_product]
  exact ⟨mul_pos (exp_pos _) (exp_pos _), mul_pos (exp_pos _) (exp_pos _)⟩

theorem principal_flux_zero (hg : 1 < γ) (he : ε = -1 ∨ ε = 1) (q v S m : ℝ) :
    let Z := principalCurve γ ε q v S m
    let c := -ε * acousticC γ q S * chi γ (-ε*m)
    (∫ r in (0:ℝ)..m, fderiv ℝ (fun M => flux γ (stateMatrixInverse γ M) +
      c • stateMatrixInverse γ M) (Z r) (Z r * shockField γ ε m)) = 0 := by
  intro Z c
  let G := fun M => flux γ (stateMatrixInverse γ M) + c • stateMatrixInverse γ M
  have hZ (r : ℝ) : HasDerivAt Z (Z r * shockField γ ε m) r :=
    principalCurve_deriv γ ε q v S m r
  have hG (r : ℝ) : ContDiffAt ℝ 1 G (Z r) := by
    have hp := principalCurve_pos γ ε q v S m r
    have hu : ContDiffAt ℝ 1 (stateMatrixInverse γ) (Z r) :=
      (stateMatrixInverse_smooth γ hp.1.ne' hp.2.ne').of_le (by simp)
    have hw : Physical γ (stateMatrixInverse γ (Z r)) := gasState_physical hg _ _ _
    have hf : ContDiffAt ℝ 1 (flux γ) (stateMatrixInverse γ (Z r)) :=
      ((flux_smooth γ).contDiffAt ((physical_open hg).mem_nhds hw)).of_le (by simp)
    exact (hf.comp (Z r) hu).add ((contDiffAt_const (c := c)).smul hu)
  have hd (r : ℝ) : HasDerivAt (fun y => G (Z y))
      (fderiv ℝ G (Z r) (Z r * shockField γ ε m)) r :=
    ((hG r).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r (hZ r)
  have hc : Continuous (fun r => fderiv ℝ G (Z r) (Z r * shockField γ ε m)) := by
    refine continuous_iff_continuousAt.mpr fun r => ?_
    have hz := (hZ r).continuousAt
    exact (((hG r).continuousAt_fderiv one_ne_zero).comp hz).clm_apply
      (hz.mul continuousAt_const)
  have h0 : Z 0 = gasMatrix γ q v S := by simp [Z,principalCurve]
  have he2 : ε^2 = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  have hm : Z m = gasMatrix γ (q+ -ε*m)
      (v + (exp (q+ -ε*m)-exp q)/(ε * acousticC γ q S * chi γ (-ε*m)))
      (S+jump γ (-ε*m)) := by
    unfold Z principalCurve
    rw [field_exp hg he]
    exact gasMatrix_shock hg he2 q v S m
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (hc.intervalIntegrable 0 m),hm,h0]
  have hneg : c = -(ε * acousticC γ q S * chi γ (-ε*m)) := by
    unfold c
    ring
  unfold G
  rw [stateMatrixInverse_gasMatrix hg,stateMatrixInverse_gasMatrix hg,hneg,neg_smul,neg_smul]
  have hr := signed_gas_rh hg he q v S (-ε*m)
  dsimp only at hr
  rw [smul_sub] at hr
  rw [add_sub_add_comm, hr]
  abel

end Glass
