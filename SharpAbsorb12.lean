import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Real
noncomputable section
namespace Glass.Interaction12

theorem sharp_absorb {A D C E s t u U δ : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hU : 0 ≤ U) (hd : 0 ≤ δ)
    (hsmall : D*C*s*t ≤ 1/2)
    (h : A ≤ D*(C*s*(U+t*(u+A))+E*δ*s)) :
    A ≤ (2*D*(C+E+1))*s*(U+t*u+δ) := by
  have h₁ := mul_le_mul_of_nonneg_right hsmall hA
  have h₂ : A ≤ 2*D*(C*s*(U+t*u)+E*δ*s) := by nlinarith only [h,h₁]
  refine h₂.trans ?_
  nlinarith [mul_nonneg (mul_nonneg hD hE) (mul_nonneg hs (add_nonneg hU (mul_nonneg ht hu))),
    mul_nonneg (mul_nonneg hD hC) (mul_nonneg hs hd),
    mul_nonneg hD (mul_nonneg hs (add_nonneg (add_nonneg hU (mul_nonneg ht hu)) hd))]
end Glass.Interaction12
