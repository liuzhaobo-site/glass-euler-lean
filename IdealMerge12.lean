import TangentMerge12
open Real
noncomputable section
namespace Glass.Interaction12

private theorem chi_mono {γ x y : ℝ} (hg : 1 < γ) (hxy : x < y) : chi γ x < chi γ y := by
  have h := alpha_bounds hg
  have h₁ := chi_sq hg x
  have h₂ := chi_sq hg y
  have hp := mul_pos (show 0 < 1-alpha γ by linarith [h.2]) (sub_pos.mpr (exp_lt_exp.mpr hxy))
  nlinarith [chi_pos hg x,chi_pos hg y]

/-- Exact ordering for two compressive shocks of the same right-going
family, and the ideal shock formed by adding the two pressure drops. -/
theorem ideal_merge_order {γ a b : ℝ} (hg : 1 < γ) (ha : 0 < a) (hb : 0 < b) :
    chi γ (-a)/chi γ a*chi γ (-b) < chi γ (-(a+b)) ∧
      chi γ (-(a+b)) < chi γ (-a) := by
  refine ⟨?_,chi_mono hg (by linarith)⟩
  let A := alpha γ
  let B := 1-A
  let X := exp (-a)
  let Y := exp (-b)
  have hA : 0 < A := (alpha_bounds hg).1
  have hB : 0 < B := by dsimp [B,A]; linarith [(alpha_bounds hg).2]
  have hX : 0 < X := exp_pos _
  have hY : 0 < Y := exp_pos _
  have hX' : X < 1 := by dsimp [X]; exact exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  have hY' : Y < 1 := by dsimp [Y]; exact exp_lt_one_iff.mpr (neg_neg_of_pos hb)
  have hpos : 0 < B*(1-X)*(A*(1+X*(1-Y))+B*X*Y) := by positivity
  have heq : X*(chi γ (-(a+b))*chi γ a)^2 - X*(chi γ (-a)*chi γ (-b))^2 =
      B*(1-X)*(A*(1+X*(1-Y))+B*X*Y) := by
    rw [mul_pow,mul_pow,chi_sq hg,chi_sq hg,chi_sq hg,chi_sq hg]
    have hXY : exp (-(a+b)) = X*Y := by dsimp [X,Y]; rw [neg_add,exp_add]
    have hXX : exp a * X = 1 := by dsimp [X]; rw [← exp_add,add_neg_cancel,exp_zero]
    rw [hXY]
    change X*((A+B*(X*Y))*(A+B*exp a))-X*((A+B*X)*(A+B*Y)) = _
    calc
      _ = (A+B*(X*Y))*(A*X+B*(exp a*X))-X*((A+B*X)*(A+B*Y)) := by ring
      _ = _ := by rw [hXX]; ring
  have hs : (chi γ (-a)*chi γ (-b))^2 < (chi γ (-(a+b))*chi γ a)^2 := by
    by_contra! h
    have hw := mul_le_mul_of_nonneg_left h hX.le
    linarith only [heq,hpos,hw]
  have hs' : chi γ (-a)*chi γ (-b) < chi γ (-(a+b))*chi γ a := by
    nlinarith [mul_pos (chi_pos hg (-a)) (chi_pos hg (-b)),mul_pos (chi_pos hg (-(a+b))) (chi_pos hg a)]
  rw [div_mul_eq_mul_div]
  exact (div_lt_iff₀ (chi_pos hg a)).mpr hs'

/-- Exact ideal shock speeds, scaled by the sound speed in the left state. -/
theorem ideal_merge_shift {γ a b c ξ ζ : ℝ} (hg : 1 < γ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let s := c*chi γ (-a)
    let v := c*(chi γ (-a)/chi γ a*chi γ (-b))
    let u := c*chi γ (-(a+b))
    |crossingShift s v u ξ ζ| ≤ ((u-v)/(s-v))*|ξ|+((s-u)/(s-v))*|ζ| := by
  intro s v u
  obtain ⟨h₁,h₂⟩ := ideal_merge_order hg ha hb
  have hv : v < u := mul_lt_mul_of_pos_left h₁ hc
  have hu : u < s := mul_lt_mul_of_pos_left h₂ hc
  exact crossingShift_between (hv.trans hu) ⟨hv.le,hu.le⟩
end Glass.Interaction12
