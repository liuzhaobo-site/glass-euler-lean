import TrainMesh12
import Shock12
open Real
noncomputable section
namespace Glass.TrainMesh12

def coeff (C B : ℝ) := 8*C*(8+B)^2
def scale (C D L B : ℝ) :=
  1 + L + (3*coeff C B + B) + (D+1)*(4*L+B+coeff C B) +
    (4*L+B+(L+2+B)+coeff C B)

variable {C D L B V c b : ℝ}

theorem small_error (hc : 0 < c) (hc' : c ≤ 1) (hb : 0 < b) (hb' : b ≤ c)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hv : 0 ≤ V) (hv' : V ≤ B*(c*b)) :
    let r := scale C D L B*√c*b
    let q := 8*C*(8*b+V)^2
    L*b^2 ≤ r ∧ 3*q+V ≤ r ∧ (D+1)*(4*L*b^2+V+q) ≤ r ∧
      4*L*b^2+V+(L*b^2+2*√c*b+V)+q ≤ r := by
  intro r q
  have he : c ≤ √c := by nlinarith [sq_sqrt hc.le,sqrt_nonneg c]
  have hh := mul_le_mul_of_nonneg_right he hb.le
  have ht : b^2 ≤ √c*b := by rw [sq]; exact mul_le_mul_of_nonneg_right (hb'.trans he) hb.le
  have hv₀ : V ≤ B*b := hv'.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hb.le hc') hB)
  have hq : q ≤ coeff C B*(√c*b) := by
    have h₁ : 8*b+V ≤ (8+B)*b := by linarith only [hv₀]
    unfold q coeff
    have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 8*b+V) h₁ 2
    rw [mul_pow] at h₂
    rw [mul_assoc (8*C)]
    exact mul_le_mul_of_nonneg_left
      (h₂.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))) (by positivity)
  have hv₁ := hv'.trans (mul_le_mul_of_nonneg_left hh hB)
  have hl := mul_le_mul_of_nonneg_left ht hL
  have hp : 0 ≤ coeff C B := by unfold coeff; positivity
  have hx : 0 ≤ √c*b := by positivity
  have h₁ : L ≤ scale C D L B := by
    unfold scale
    linarith only [show 0 ≤ 3*coeff C B+B by positivity,
     show 0 ≤ (D+1)*(4*L+B+coeff C B) by positivity,
     show 0 ≤ 4*L+B+(L+2+B)+coeff C B by positivity]
  have h₂ : 3*coeff C B+B ≤ scale C D L B := by
    unfold scale
    linarith only [hL,show 0 ≤ (D+1)*(4*L+B+coeff C B) by positivity,
      show 0 ≤ 4*L+B+(L+2+B)+coeff C B by positivity]
  have h₃ : (D+1)*(4*L+B+coeff C B) ≤ scale C D L B := by
    unfold scale
    linarith only [hL,hB,hp]
  have h₄ : 4*L+B+(L+2+B)+coeff C B ≤ scale C D L B := by
    unfold scale
    linarith only [hL,hB,hp,show 0 ≤ (D+1)*(4*L+B+coeff C B) by positivity]
  unfold r
  rw [mul_assoc (scale C D L B)]
  refine ⟨hl.trans (mul_le_mul_of_nonneg_right h₁ hx),?_,?_,?_⟩
  · linarith only [hq,hv₁,mul_le_mul_of_nonneg_right h₂ hx]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h₃ hx)
    rw [mul_assoc (D+1)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hl,hv₁,hq]) (by positivity)
  · linarith only [hl,hv₁,hq,mul_le_mul_of_nonneg_right h₄ hx]
end Glass.TrainMesh12

