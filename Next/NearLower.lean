import Paper.Defs.Euler
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! §6.2. Stability of the quantitative lower bound for the tilted derivative. -/
namespace Glass

theorem near_lower {A B : State →L[ℝ] State} {b K : ℝ} (hb : 0 < b) (hK : 0 < K)
    (hl : ∀ w, ‖w‖ ≤ K/b*‖A w‖) (h : ‖B-A‖ ≤ b/(2*K)) :
    Function.Injective B ∧ ∀ w, ‖w‖ ≤ 2*K/b*‖B w‖ := by
  have hB (w : State) : ‖w‖ ≤ 2*K/b*‖B w‖ := by
    have hd : ‖A w - B w‖ ≤ b/(2*K)*‖w‖ := by
      rw [norm_sub_rev]
      exact ((B-A).le_opNorm w).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    have hu := (hl w).trans (mul_le_mul_of_nonneg_left
      ((norm_le_norm_sub_add (A w) (B w)).trans (add_le_add hd le_rfl)) (div_pos hK hb).le)
    rw [mul_add,← mul_assoc,show K/b*(b/(2*K)) = 1/2 by field_simp] at hu
    rw [mul_div_assoc]
    linarith only [hu]
  refine ⟨(injective_iff_map_eq_zero B).mpr ?_,hB⟩
  intro w hw
  have hh := hB w
  rw [hw,norm_zero,mul_zero] at hh
  exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))

end Glass
