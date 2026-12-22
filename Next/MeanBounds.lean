import Paper.Sections.InterpError

open Set MeasureTheory
namespace Glass

theorem midMean_norm_bound {N i : ℕ} (hN : 2 ≤ N) (hi : i < N)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {A : ℝ} (hf : ∀ x ∈ Ioo (0:ℝ) 1, ‖f x‖ ≤ A) :
    ‖midMean N i f‖ ≤ A := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [midMean,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const
    (by simp [midCell]) (fun x hx => hf x (midCell_subset hN hi hx))) (by positivity)).trans_eq ?_
  rw [midCell_volume hN]
  field_simp

theorem midMean_dist_bound {N i : ℕ} (hN : 2 ≤ N) (hi : i < N)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {A : ℝ} {y : E} (hf : BoundedVariationOn f (Ioo 0 1))
    (he : ∀ x ∈ Ioo (0:ℝ) 1, ‖f x - y‖ ≤ A) :
    ‖midMean N i f - y‖ ≤ A := by
  simp only [sub_eq_add_neg] at he ⊢
  rw [← midMean_shift hN hi hf]
  exact midMean_norm_bound hN hi he

end Glass
