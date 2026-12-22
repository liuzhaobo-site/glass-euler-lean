import PaperJump12
import Paper.Sections.Gain

/-! The lower time bounds of Theorem 2.2 via the production measure,
its pure-jump support, and the pressure density estimate (3.10). -/
open MeasureTheory Set
namespace Glass

theorem paper_lower_bounds {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ R a : ℝ, 0 < R ∧ 0 < a ∧
    ∀ L T ρ δ : ℝ, 0 < L → 0 < ρ → ρ ≤ R → 0 < δ → δ ≤ R →
    (T ∈ FreeTimes γ L p ρ δ → a * (L * (1 + δ/ρ^3)) ≤ T) ∧
    (∀ q, p ≠ q → T ∈ FixedTimes γ L p ρ δ q →
      a * (L * (1 + (entropy γ q - entropy γ p)/ρ^3)) ≤ T) ∧
    (∀ u v, Physical γ u → ‖u-p‖ ≤ R → u ≠ v → T ∈ PairTimes γ L p ρ u v →
      a * (L * (1 + (entropy γ v - entropy γ u)/ρ^3)) ≤ T) := by
  obtain ⟨r,C,D,hr,hC,hD,hg'⟩ := JumpSign12.paper_jump_gain hg
    (isCompact_singleton (x:=p)) (singleton_subset_iff.mpr hp)
  refine lower_of_total hg hp hr (mul_pos hC hD) ?_
  intro L T ρ hL hT hρ hs U hu hb
  obtain ⟨_,_,_,_,_,_,_,_,h₁,h₂,_⟩ :=
    ((hg' p (mem_singleton p)).2 L T ρ hL hT hρ hs U hu hb).1
  exact h₁.2.trans h₂

end Glass
