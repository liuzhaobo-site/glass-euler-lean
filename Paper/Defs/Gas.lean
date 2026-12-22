import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace Glass

def alpha (γ : ℝ) := (γ - 1) / (2 * γ)
def chi (γ b : ℝ) := Real.sqrt (alpha γ + (1 - alpha γ) * Real.exp b)
def jump (γ b : ℝ) := (γ + 1) * b + 2 * γ * Real.log (chi γ (-b) / chi γ b)

theorem alpha_bounds {γ : ℝ} (hγ : 1 < γ) : 0 < alpha γ ∧ alpha γ < 1 / 2 := by
  have hg : 0 < γ := by linarith
  unfold alpha
  constructor
  · exact div_pos (by linarith) (by positivity)
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

theorem alpha_threshold {γ : ℝ} (hγ : 1 < γ) : 1 / 5 ≤ alpha γ ↔ 5 / 3 ≤ γ := by
  have hg : 0 < γ := by linarith
  unfold alpha
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  constructor <;> intro h <;> linarith

end Glass
