import Next.GeneratorRegular

/-! A joint modulus for the two matrix fields entering the principal column. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ r δ C w : ℝ} {φ H₀ : ℝ → ℝ} {L N : ℕ}
    {κ ν : Type} [Fintype κ] [Fintype ν]

theorem principal_inputs (hg : 1 < γ) (I : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, ε = -1 ∨ ε = 1 →
      ∀ R : ℝ → GasMatrix, R = shockField γ ε ∨ R = deriv (shockField γ ε) →
      ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ d : ℝ, 0 ≤ d → |a-b| ≤ I*d →
        ‖R a‖ ≤ B ∧ ‖R b‖ ≤ B ∧ ‖R a - R b‖ ≤ B*d := by
  obtain ⟨M,hM,hm,_⟩ := generator_bound hg
  obtain ⟨K,_,hk⟩ := shockField_lipschitz_both hg
  obtain ⟨A,hA,ha⟩ := shock_deriv_regular hg
  let J := max M (max (K:ℝ) A)
  have hj : M ≤ J := le_max_left _ _
  have hj' : (K:ℝ) ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have hj'' : A ≤ J := (le_max_right _ _).trans (le_max_right _ _)
  have hJ := hM.le.trans hj
  let B := max J (J*I)
  have hb : J ≤ B := le_max_left _ _
  refine ⟨B,hJ.trans hb,?_⟩
  intro ε he R hR a h₁ b h₂ d hd hab
  have aux : J*|a-b| ≤ B*d := by
    refine (mul_le_mul_of_nonneg_left hab hJ).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hd
  rcases hR with rfl|rfl
  · refine ⟨(hm ε he a h₁).1.trans (hj.trans hb),(hm ε he b h₂).1.trans (hj.trans hb),?_⟩
    have h := (hk ε he).norm_sub_le h₁ h₂
    rw [Real.norm_eq_abs] at h
    exact h.trans ((mul_le_mul_of_nonneg_right hj' (abs_nonneg _)).trans aux)
  · exact ⟨(ha ε he a h₁).1.trans (hj''.trans hb),(ha ε he b h₂).1.trans (hj''.trans hb),
      ((ha ε he a h₁).2 b h₂).trans
        ((mul_le_mul_of_nonneg_right hj'' (abs_nonneg _)).trans aux)⟩

end Glass.LeafTable
