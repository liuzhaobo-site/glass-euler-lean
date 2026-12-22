import Next.ContinuingStep
open Finset Real
noncomputable section
namespace Glass.Interaction12

def transverseStrength (i : Fin 3) (q : ℝ × ℝ × ℝ) : ℝ :=
  ∑ j : Fin 3, if j = i then 0 else |waveComponent j q|

theorem transverse_nonneg (i : Fin 3) (q : ℝ × ℝ × ℝ) : 0 ≤ transverseStrength i q := by
  unfold transverseStrength
  exact sum_nonneg fun j _ => by split <;> positivity

theorem transverse_norm (i : Fin 3) (q : ℝ × ℝ × ℝ) :
    ‖q-waveSlot i (waveComponent i q)‖ ≤ transverseStrength i q := by
  fin_cases i <;> simp [transverseStrength,Fin.sum_univ_succ,waveSlot,waveComponent,Prod.norm_def,Real.norm_eq_abs]
  all_goals
    apply max_le <;> first | positivity | linarith [abs_nonneg q.1,abs_nonneg q.2.1,abs_nonneg q.2.2]
end Glass.Interaction12
