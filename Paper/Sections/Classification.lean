import Paper.Sections.EntropyFlux
import Paper.Sections.EntropyOrder
import Paper.Sections.EntropyFactor

/-! The alternative admissibility argument uses the smooth entropy pair
identity on the physical state set, and convexity of E. -/
open scoped ContDiff
namespace Glass

theorem classify_entropy {γ : ℝ} {E Q : State → ℝ}
    (hg : 1 < γ) (hq : EntropyPair γ E Q) :
    ∃ A B C D : ℝ, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Antitone g ∧
      (∀ u, Physical γ u → E u = A * u 0 + B * u 1 + C * u 2 + g (entropy γ u)) ∧
      ∀ u, Physical γ u → Q u = A * flux γ u 0 + B * flux γ u 1 + C * flux γ u 2 + D := by
  obtain ⟨A,B,C,D,hf⟩ := entropy_flux_classification hg hq
  obtain ⟨g,hg',he⟩ := entropy_factor_smooth hg hq A B C D hf
  exact ⟨A,B,C,D,g,hg',entropy_order hg E hq.2.2.1 A B C g he,he,hf⟩

end Glass
