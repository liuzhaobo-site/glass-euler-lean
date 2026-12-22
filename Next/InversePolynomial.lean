import Paper.Sections.RelativeFlux
import Mathlib.Tactic.Module

noncomputable section
namespace Glass

theorem inverse_polynomial (A : State →L[ℝ] State) {a d : ℝ}
    (h : ∀ w : State, A (A (A w)) = a • A w)
    (hd : 1 < a*d^2) (w : State) :
    let v := w + d • A w
    v + (d / (a*d^2-1)) • (A v - d • A (A v)) = w := by
  intro v
  have hpow : A v - d • A (A v) = (1-a*d^2) • A w := by
    unfold v
    simp only [map_add,map_smul,h w,smul_add,smul_smul]
    module
  rw [hpow,smul_smul,show d/(a*d^2-1)*(1-a*d^2) = -d by
    rw [show 1-a*d^2 = -(a*d^2-1) by ring,mul_neg,
      div_mul_cancel₀ _ (sub_pos.mpr hd).ne']]
  unfold v
  rw [neg_smul,add_neg_cancel_right]

theorem inverse_polynomial_bound (A : State →L[ℝ] State) {a d b M : ℝ}
    (h : ∀ w : State, A (A (A w)) = a • A w)
    (hb : 0 < b) (hb' : b ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (ha : b/16 ≤ a*d^2-1) (hM : ‖A‖ ≤ M) (w : State) :
    ‖w‖ ≤ ((1+16*(M+M*M))/b) * ‖w + d • A w‖ := by
  let v := w + d • A w
  have hM₀ := (norm_nonneg A).trans hM
  have hpos : 0 < a*d^2-1 := lt_of_lt_of_le (by positivity) ha
  have h₁ : d/(a*d^2-1) ≤ 16/b := by
    rw [div_le_div_iff₀ hpos hb]
    linarith only [ha,mul_le_mul_of_nonneg_right hd' hb.le]
  have h₂ (x : State) : ‖A x‖ ≤ M*‖x‖ :=
    (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have h₃ : ‖A v - d • A (A v)‖ ≤ (M+M*M)*‖v‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hd.le,add_mul,mul_assoc]
    exact add_le_add (h₂ _) ((mul_le_of_le_one_left (norm_nonneg _) hd').trans
      ((h₂ _).trans (mul_le_mul_of_nonneg_left (h₂ _) hM₀)))
  have h₄ : v + (d / (a*d^2-1)) • (A v - d • A (A v)) = w :=
    inverse_polynomial A h (by linarith only [hpos]) w
  calc
    ‖w‖ = ‖v + (d/(a*d^2-1)) • (A v-d • A (A v))‖ := congrArg norm h₄.symm
    _ ≤ ‖v‖ + 16/b*((M+M*M)*‖v‖) := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul,Real.norm_of_nonneg (div_pos hd hpos).le]
      exact mul_le_mul h₁ h₃ (norm_nonneg _) (by positivity)
    _ = ((b+16*(M+M*M))/b)*‖v‖ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (add_le_add hb' le_rfl) hb.le) (norm_nonneg _)

end Glass
