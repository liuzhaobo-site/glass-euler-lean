import Paper.Defs.Gas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Order.Monotone.Odd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Temporal shock entropy increments, §3.1, (chi) and (cube). -/
noncomputable section
open Real Set
namespace Glass
variable {γ b : ℝ}

private theorem radicand_pos (hγ : 1 < γ) (b : ℝ) :
    0 < alpha γ + (1 - alpha γ) * exp b := by
  obtain ⟨ha, ha'⟩ := alpha_bounds hγ
  exact add_pos ha (mul_pos (by linarith) (exp_pos _))

theorem chi_pos (hγ : 1 < γ) (b : ℝ) : 0 < chi γ b :=
  Real.sqrt_pos.2 (radicand_pos hγ b)

theorem chi_sq (hγ : 1 < γ) (b : ℝ) :
    chi γ b ^ 2 = alpha γ + (1 - alpha γ) * exp b :=
  Real.sq_sqrt (radicand_pos hγ b).le

@[simp] theorem chi_zero (γ : ℝ) : chi γ 0 = 1 := by
  simp [chi]

theorem jump_neg (hγ : 1 < γ) (b : ℝ) : jump γ (-b) = -jump γ b := by
  unfold jump
  rw [neg_neg, log_div (chi_pos hγ b).ne' (chi_pos hγ _).ne',
    log_div (chi_pos hγ (-b)).ne' (chi_pos hγ _).ne']
  ring

@[simp] theorem jump_zero (γ : ℝ) : jump γ 0 = 0 := by
  simp [jump]

private theorem jump_expand (hγ : 1 < γ) :
    jump γ = fun b => (γ + 1) * b + γ *
      (log (alpha γ + (1 - alpha γ) * exp (-b)) -
       log (alpha γ + (1 - alpha γ) * exp b)) := by
  funext b
  unfold jump
  rw [log_div (chi_pos hγ _).ne' (chi_pos hγ _).ne']
  unfold chi
  rw [log_sqrt (radicand_pos hγ _).le, log_sqrt (radicand_pos hγ _).le]
  ring

private theorem deriv_algebra {a x y : ℝ}
    (ha : γ * (2*a - 1) + 1 = 0) (hxy : x*y = 1)
    (hx : 0 < a + (1-a)*x) (hy : 0 < a + (1-a)*y) :
    1 - 1 / ((a + (1-a)*x) * (a + (1-a)*y)) =
    (γ + 1) * 1 + γ * ((1-a)*(y*(-1))/(a+(1-a)*y) - (1-a)*x/(a+(1-a)*x)) := by
  field_simp
  linear_combination -ha + γ*(1-a)^2*hxy

theorem jump_deriv (hγ : 1 < γ) (b : ℝ) :
    HasDerivAt (jump γ) (1 - 1 / (chi γ b ^ 2 * chi γ (-b) ^ 2)) b := by
  have ha : γ * (2 * alpha γ - 1) + 1 = 0 := by
    have h : γ ≠ 0 := by linarith
    unfold alpha
    field_simp
    ring
  have hxy : exp b * exp (-b) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [jump_expand hγ, chi_sq hγ, chi_sq hγ,
    deriv_algebra ha hxy (radicand_pos hγ _) (radicand_pos hγ _)]
  have hd := hasDerivAt_id' b
  have hp := ((Real.hasDerivAt_exp b).const_mul (1-alpha γ)).const_add (alpha γ)
  have hn := (hd.neg.exp.const_mul (1-alpha γ)).const_add (alpha γ)
  exact (hd.const_mul (γ+1)).add (((hn.log (radicand_pos hγ _).ne').sub
    (hp.log (radicand_pos hγ _).ne')).const_mul γ)

/-- Coefficient in the product of the two squared speed factors. -/
def shockCoeff (γ : ℝ) : ℝ := alpha γ * (1 - alpha γ)

theorem shockCoeff_pos (hγ : 1 < γ) : 0 < shockCoeff γ := by
  obtain ⟨ha, ha'⟩ := alpha_bounds hγ
  exact mul_pos ha (by linarith)

private def denom (γ b : ℝ) := 1 + shockCoeff γ * (exp b + exp (-b) - 2)

private theorem denom_eq (hγ : 1 < γ) (b : ℝ) :
    denom γ b = chi γ b ^ 2 * chi γ (-b) ^ 2 := by
  rw [chi_sq hγ, chi_sq hγ]
  have hxy : exp b * exp (-b) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  unfold denom shockCoeff
  linear_combination -(1-alpha γ)^2*hxy

private theorem denom_pos (hγ : 1 < γ) (b : ℝ) : 0 < denom γ b := by
  rw [denom_eq hγ]
  exact mul_pos (pow_pos (chi_pos hγ _) _) (pow_pos (chi_pos hγ _) _)

private theorem exp_gap (b : ℝ) :
    exp b + exp (-b) - 2 = (exp b - 1)^2 / exp b := by
  rw [exp_neg]
  field_simp
  ring

theorem jump_deriv_pos (hγ : 1 < γ) (hb : b ≠ 0) : 0 < deriv (jump γ) b := by
  have h : exp b - 1 ≠ 0 := sub_ne_zero.mpr (fun he => hb (exp_injective (he.trans exp_zero.symm)))
  have hden : 1 < denom γ b := by
    rw [denom, exp_gap]
    exact lt_add_of_pos_right _ (mul_pos (shockCoeff_pos hγ)
      (div_pos (sq_pos_of_ne_zero h) (exp_pos _)))
  rw [(jump_deriv hγ b).deriv, ← denom_eq hγ]
  exact sub_pos.mpr ((div_lt_one (denom_pos hγ _)).2 hden)

theorem jump_strictMono (hγ : 1 < γ) : StrictMono (jump γ) := by
  apply strictMono_of_odd_strictMonoOn_nonneg (jump_neg hγ)
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun b _ => (jump_deriv hγ b).continuousAt.continuousWithinAt)
  rw [interior_Ici]
  exact fun _ h => jump_deriv_pos hγ (mem_Ioi.mp h).ne'

theorem jump_pos (hγ : 1 < γ) (hb : 0 < b) : 0 < jump γ b := by
  simpa using jump_strictMono hγ hb

private theorem denom_deriv (γ b : ℝ) :
    HasDerivAt (denom γ) (shockCoeff γ * (exp b - exp (-b))) b := by
  have h := (((Real.hasDerivAt_exp b).add
    (hasDerivAt_id' b).neg.exp).sub_const 2).const_mul (shockCoeff γ)
  simpa only [mul_neg, mul_one, sub_eq_add_neg, denom] using! h.const_add 1

private theorem jump_second (hγ : 1 < γ) (b : ℝ) :
    HasDerivAt (deriv (jump γ)) (shockCoeff γ * (exp b - exp (-b)) / denom γ b ^ 2) b := by
  have heq : deriv (jump γ) = fun x => 1 - (denom γ x)⁻¹ := by
    funext x
    rw [(jump_deriv hγ x).deriv, denom_eq hγ, one_div]
  rw [heq]
  simpa only [neg_div, neg_neg] using!
    ((denom_deriv γ b).inv (denom_pos hγ b).ne').const_sub 1

theorem jump_second_pos (hγ : 1 < γ) (hb : 0 < b) :
    0 < deriv (deriv (jump γ)) b := by
  rw [(jump_second hγ b).deriv]
  exact div_pos (mul_pos (shockCoeff_pos hγ) (sub_pos.mpr (exp_lt_exp.mpr (by linarith))))
    (pow_pos (denom_pos hγ _) _)

private theorem exp_bounds (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    b ≤ exp b - 1 ∧ exp b - 1 ≤ 2*b ∧ b/2 ≤ 1-exp (-b) ∧ 1-exp (-b) ≤ b := by
  have hx := Real.add_one_le_exp b
  have hy := Real.add_one_le_exp (-b)
  have hxy : exp b * exp (-b) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h2 : exp b ≤ 2 := by
    nlinarith [mul_nonneg (exp_pos b).le (show 0 ≤ exp (-b) - 1/2 by linarith)]
  have he : exp b - 1 = exp b * (1 - exp (-b)) := by linarith
  have hm : exp b - 1 ≤ 2 * (1 - exp (-b)) := by
    rw [he]
    exact mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hb)))
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem gap_bounds (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    b^2/2 ≤ exp b + exp (-b) - 2 ∧ exp b + exp (-b) - 2 ≤ 2*b^2 := by
  obtain ⟨hx, hx', hy, hy'⟩ := exp_bounds hb hb'
  have hxy : exp b * exp (-b) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hl := mul_le_mul hx hy (by positivity) (hb.trans hx)
  have hu := mul_le_mul hx' hy' (le_trans (by positivity) hy) (by positivity)
  constructor <;> nlinarith

private theorem denom_bounds (hγ : 1 < γ) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    1 ≤ denom γ b ∧ denom γ b ≤ 2 ∧
    shockCoeff γ * (b^2/2) ≤ denom γ b - 1 ∧
    denom γ b - 1 ≤ shockCoeff γ * (2*b^2) := by
  have ha := alpha_bounds hγ
  have hc : shockCoeff γ ≤ 1 := by
    unfold shockCoeff
    nlinarith [sq_nonneg (alpha γ)]
  have hpos := (shockCoeff_pos hγ).le
  obtain ⟨hl, hu⟩ := gap_bounds hb hb'
  have hl' : 0 ≤ exp b + exp (-b) - 2 := le_trans (by positivity) hl
  have hu' : exp b + exp (-b) - 2 ≤ 1 := hu.trans (by nlinarith)
  unfold denom
  refine ⟨le_add_of_nonneg_right (mul_nonneg hpos hl'), ?_, ?_, ?_⟩
  · linarith [mul_le_mul hc hu' hl' zero_le_one]
  · linarith [mul_le_mul_of_nonneg_left hl hpos]
  · linarith [mul_le_mul_of_nonneg_left hu hpos]

theorem jump_deriv_bounds (hγ : 1 < γ) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    shockCoeff γ / 4 * b^2 ≤ deriv (jump γ) b ∧ deriv (jump γ) b ≤ 2 * shockCoeff γ * b^2 := by
  obtain ⟨h1, h2, hl, hu⟩ := denom_bounds hγ hb hb'
  have hd := denom_pos hγ b
  have hc := shockCoeff_pos hγ
  have he : deriv (jump γ) b = (denom γ b - 1) / denom γ b := by
    rw [(jump_deriv hγ b).deriv, ← denom_eq hγ, sub_div, div_self hd.ne']
  rw [he, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ shockCoeff γ / 4 * b^2 by positivity)]
  · linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * shockCoeff γ * b^2 by positivity)]

theorem jump_second_le (hγ : 1 < γ) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    deriv (deriv (jump γ)) b ≤ 3 * shockCoeff γ * b := by
  rw [(jump_second hγ b).deriv, div_le_iff₀ (pow_pos (denom_pos hγ _) _)]
  have hc := shockCoeff_pos hγ
  have h1 : 1 ≤ denom γ b ^ 2 := one_le_pow₀ (denom_bounds hγ hb hb').1
  obtain ⟨_, hx, _, hy⟩ := exp_bounds hb hb'
  have hu : exp b - exp (-b) ≤ 3*b := by linarith
  linarith [mul_le_mul_of_nonneg_left hu hc.le,
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 * shockCoeff γ * b by positivity)]


/-- Cauchy's mean value theorem with comparison function x³. -/
theorem jump_bounds (hγ : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1/2) :
    shockCoeff γ / 12 * b^3 ≤ jump γ b ∧ jump γ b ≤ (2 * shockCoeff γ / 3) * b^3 := by
  have hj : ∀ x, HasDerivAt (jump γ) (deriv (jump γ) x) x :=
    fun x => (jump_deriv hγ x).differentiableAt.hasDerivAt
  have hp : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y^3) (3*x^2) x := by
    intro x
    simpa using (hasDerivAt_id' x).fun_pow 3
  obtain ⟨x, hx, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (jump γ) (deriv (jump γ)) hb (fun y _ => (hj y).continuousAt.continuousWithinAt)
    (fun y _ => hj y) (fun y => y^3) (fun y => 3*y^2)
    (fun y _ => (hp y).continuousAt.continuousWithinAt) (fun y _ => hp y)
  simp only [zero_pow (by decide : 3 ≠ 0), jump_zero, sub_zero] at heq
  obtain ⟨hl, hu⟩ := jump_deriv_bounds hγ hx.1.le (hx.2.le.trans hb')
  have hx2 := pow_pos hx.1 2
  constructor
  · apply le_of_mul_le_mul_right _ hx2
    linarith [mul_le_mul_of_nonneg_left hl (pow_pos hb 3).le]
  · apply le_of_mul_le_mul_right _ hx2
    linarith [mul_le_mul_of_nonneg_left hu (pow_pos hb 3).le]

/-- Equation (cube), with common comparison constants on the explicit interval (0,1/2]. -/
theorem jump_cube (hγ : 1 < γ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ b : ℝ, 0 < b → b ≤ 1/2 →
      (c*b^3 ≤ jump γ b ∧ jump γ b ≤ C*b^3) ∧
      (c*b^2 ≤ deriv (jump γ) b ∧ deriv (jump γ) b ≤ C*b^2) ∧
      (0 < deriv (deriv (jump γ)) b ∧ deriv (deriv (jump γ)) b ≤ C*b) := by
  have hc := shockCoeff_pos hγ
  refine ⟨shockCoeff γ / 12, 3 * shockCoeff γ, by positivity, by positivity, ?_⟩
  intro b hb hb'
  obtain ⟨hl, hu⟩ := jump_bounds hγ hb hb'
  obtain ⟨hl', hu'⟩ := jump_deriv_bounds hγ hb.le hb'
  refine ⟨⟨hl, hu.trans ?_⟩, ⟨le_trans ?_ hl', hu'.trans ?_⟩,
    jump_second_pos hγ hb, jump_second_le hγ hb.le hb'⟩
  all_goals exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Glass
