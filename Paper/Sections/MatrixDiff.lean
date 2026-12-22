import Paper.Sections.Relative
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

noncomputable section
open Real
open scoped Matrix.Norms.Elementwise
namespace Glass

theorem gas_conjugate (γ q v S r s t : ℝ) :
    gasMatrix γ q v S * gasGenerator γ r s t * (gasMatrix γ q v S)⁻¹ =
      gasGenerator γ r s (gasH γ q S*t - √γ*v*(alpha γ*r+beta γ*s)) := by
  have h : gasH γ q S ≠ 0 := (exp_pos _).ne'
  rw [gasMatrix_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gasMatrix,gasGenerator,triLie,triGroup,Matrix.mul_apply,Fin.sum_univ_succ]
  all_goals field_simp
  all_goals ring

theorem gas_matrix_deriv (γ : ℝ) {q v S : ℝ → ℝ} {x r s t : ℝ}
    (hq : HasDerivAt q r x) (hv : HasDerivAt v t x) (hs : HasDerivAt S s x) :
    HasDerivAt (fun y => gasMatrix γ (q y) (v y) (S y))
      (gasMatrix γ (q x) (v x) (S x) *
        gasGenerator γ r s (√γ*t/gasH γ (q x) (S x))) x := by
  have h : gasH γ (q x) (S x) ≠ 0 := (exp_pos _).ne'
  have H : HasDerivAt (fun y => gasH γ (q y) (S y))
      (gasH γ (q x) (S x)*(alpha γ*r+beta γ*s)) x :=
    ((hq.const_mul (alpha γ)).add (hs.const_mul (beta γ))).exp
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [gasMatrix,gasGenerator,triLie,triGroup,Matrix.mul_apply,Fin.sum_univ_succ,
      mul_div_cancel₀ _ h]
  all_goals first | exact H | exact (hv.const_mul _) | exact hs.exp | exact hasDerivAt_const _ _

theorem gas_log_deriv (γ : ℝ) {q v S : ℝ → ℝ} {x r s t : ℝ}
    (hq : HasDerivAt q r x) (hv : HasDerivAt v t x) (hs : HasDerivAt S s x) :
    (gasMatrix γ (q x) (v x) (S x))⁻¹ *
        deriv (fun y => gasMatrix γ (q y) (v y) (S y)) x =
      gasGenerator γ r s (√γ*t/gasH γ (q x) (S x)) := by
  refine (congrArg (fun a : GasMatrix => (gasMatrix γ (q x) (v x) (S x))⁻¹ * a)
    (gas_matrix_deriv γ hq hv hs).deriv).trans ?_
  rw [← mul_assoc,
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (gasMatrix_isUnit _ _ _ _)),one_mul]

end Glass
