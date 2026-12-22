import Paper.Sections.GeneratorBound
import Paper.Sections.Compatibility

/-! §8.4. Uniform dependence of the acoustic generators on the mass,
including the zero-mass endpoint, in the matrix row-sum norm. -/

open Set
open scoped NNReal Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ : ℝ}

theorem shockField_lipschitz (hg : 1 < γ) (σ : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (shockField γ σ) (Icc 0 1) :=
  (shockField_smooth hg σ).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_Icc (0:ℝ) 1) isCompact_Icc

theorem shockField_lipschitz_both (hg : 1 < γ) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ σ : ℝ, σ = -1 ∨ σ = 1 →
      LipschitzOnWith K (shockField γ σ) (Icc 0 1) := by
  obtain ⟨K,hK,hb,_⟩ := generator_bound hg
  refine ⟨⟨K,hK.le⟩,hK,?_⟩
  intro σ hσ
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm, Real.dist_eq]
  have hl := shockField_gap hg hK.le (fun m hm => (hb σ hσ m hm).2) le_rfl hx hy
  rw [mul_one] at hl
  exact hl

end Glass
