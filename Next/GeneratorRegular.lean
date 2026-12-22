import Next.SliceFieldRegular

/-! §§7.2, 8.4. Regularity of the derivative in the principal columns.
Global smoothness gives the two-sided derivative even at zero and one. -/

open Set
open scoped NNReal Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ : ℝ}

theorem shock_deriv_continuousOn (hg : 1 < γ) (σ : ℝ) :
    ContinuousOn (deriv (shockField γ σ)) (Icc (0:ℝ) 1) :=
  ((shockField_smooth hg σ).continuous_deriv (by simp)).continuousOn

theorem shock_deriv_lipschitz (hg : 1 < γ) (σ : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (deriv (shockField γ σ)) (Icc 0 1) :=
  (contDiff_infty_iff_deriv.mp (shockField_smooth hg σ)).2.contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_Icc (0:ℝ) 1) isCompact_Icc

theorem shock_deriv_regular (hg : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ = -1 ∨ σ = 1 → ∀ a ∈ Icc (0:ℝ) 1,
      ‖deriv (shockField γ σ) a‖ ≤ C ∧ ∀ b ∈ Icc (0:ℝ) 1,
      ‖deriv (shockField γ σ) a - deriv (shockField γ σ) b‖ ≤ C * |a - b| := by
  obtain ⟨B,hB,hb,_⟩ := generator_bound hg
  obtain ⟨L,hl⟩ := shock_deriv_lipschitz hg (-1)
  obtain ⟨R,hr⟩ := shock_deriv_lipschitz hg 1
  let C := max B (max (L:ℝ) (R:ℝ))
  have hc : B ≤ C := le_max_left _ _
  have hlc : (L:ℝ) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hrc : (R:ℝ) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hB.trans_le hc,?_⟩
  intro σ hσ a ha
  refine ⟨(hb σ hσ a ha).2.trans ((mul_le_of_le_one_right hB.le ha.2).trans hc),?_⟩
  intro b hbb
  rw [← dist_eq_norm,← Real.dist_eq]
  rcases hσ with rfl | rfl
  · exact (hl.dist_le_mul a ha b hbb).trans (mul_le_mul_of_nonneg_right hlc dist_nonneg)
  · exact (hr.dist_le_mul a ha b hbb).trans (mul_le_mul_of_nonneg_right hrc dist_nonneg)

end Glass
