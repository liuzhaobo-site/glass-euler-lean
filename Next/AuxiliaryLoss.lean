import Next.PhysicalLoss

open Set
namespace Glass

/-- The positive part of the loss bounds the adverse contribution to
the weak inequality for every nonnegative test. -/
theorem auxiliary_loss {γ : ℝ} (hg : 1 < γ) {E Q : State → ℝ} (h : EntropyPair γ E Q)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) {S : ℝ} (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ q ∈ K, ∀ s : ℝ, |s| ≤ S →
    |fluxLoss E Q s (rowGas γ p) (rowGas γ q)| ≤ C * ‖q-p‖ := by
  obtain ⟨D,hD,hd⟩ := row_lipschitz hg h hK
  refine ⟨(1+S)*D,by positivity,?_⟩
  intro p hp q hq s hs
  let a := E (rowGas γ q) - E (rowGas γ p)
  let b := Q (rowGas γ q) - Q (rowGas γ p)
  have h₁ : |a|+|b| ≤ D * ‖q-p‖ := hd p hp q hq
  refine (abs_sub b (s*a)).trans ?_
  rw [abs_mul]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₁ hS,
    mul_nonneg hS (abs_nonneg b),abs_nonneg a,mul_le_mul_of_nonneg_right hs (abs_nonneg a)]

end Glass

