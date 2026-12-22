import Next.BranchTie
import Paper.Sections.GapOrder
import Paper.Sections.Blend

/-! §§7.2, 8.4. Sorting a tied configuration in two ways preserves
the blending weights and masses when each leaf keeps its label. -/

namespace Glass.LeafTable

variable {L : ℕ}

theorem tie_groupWeight (Z : Fin L → ℝ) (σ ρ : Equiv.Perm (Fin L))
    (hσ : Monotone (Z ∘ σ)) (hρ : Monotone (Z ∘ ρ))
    (H₀ : ℝ → ℝ) (w t : ℝ) (i j : Fin L) :
    groupWeight H₀ w (Z ∘ ρ) t i j =
      groupWeight H₀ w (Z ∘ σ) t ((ρ.trans σ.symm) i) ((ρ.trans σ.symm) j) := by
  rw [← orderFreeWeight_eq_groupWeight H₀ w t Z ρ hρ,
    ← orderFreeWeight_eq_groupWeight H₀ w t Z σ hσ]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]

theorem tie_blend (Z m : Fin L → ℝ) (σ ρ : Equiv.Perm (Fin L))
    (hσ : Monotone (Z ∘ σ)) (hρ : Monotone (Z ∘ ρ))
    (H₀ : ℝ → ℝ) (w t : ℝ) (i : Fin L) :
    blendMass (groupWeight H₀ w (Z ∘ ρ) t) (m ∘ (ρ.trans σ.symm)) i =
      blendMass (groupWeight H₀ w (Z ∘ σ) t) m ((ρ.trans σ.symm) i) := by
  simp only [blendMass, tie_groupWeight Z σ ρ hσ hρ, Function.comp_apply]
  exact Equiv.sum_comp (ρ.trans σ.symm)
    (fun j => groupWeight H₀ w (Z ∘ σ) t ((ρ.trans σ.symm) i) j * m j)

end Glass.LeafTable
