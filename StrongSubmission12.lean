import FinalResults12
import StrongControls12

/-! Direct entry for Theorem 2.1 with simultaneous strong temporal
and spatial traces in the conserved and primitive variables. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Glass.Submission12
open Boundary12

theorem theorem_2_1_strong : ∀ γ L : ℝ, 1 < γ → 0 < L → ∀ a b : State,
    PhysicalW a → PhysicalW b → entropyW γ a < entropyW γ b → ∀ η : ℝ, 0 < η →
    ∃ ε T : ℝ, 0 < ε ∧ ∃ hT : 0 < T, ∀ f : Profile, Near L a ε f →
    ∃ w : Path, Admissible γ L T (fun t x => conserved γ (w t x)) ∧
      (∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, PhysicalW (w t x)) ∧
      TimeLip L T w ∧ SliceEq L (w 0) f ∧ SliceEq L (w T) (const b) ∧
      (∀ t ∈ Icc 0 T, tv L (w t) ≤ ENNReal.ofReal η) ∧
      StrongEnds L T w f (const b) ∧ StrongControls L hT PhysicalW w ∧
      TimeLip L T (fun t x => conserved γ (w t x)) ∧
      StrongEnds L T (fun t x => conserved γ (w t x)) (conserved γ ∘ f) (const (conserved γ b)) ∧
      StrongControls L hT (Physical γ) (fun t x => conserved γ (w t x)) := by
  intro γ L hg hL a b ha hb hs η hη
  exact strong_global theorem_2_1_with_controls hg hL ha hb hs hη

end Glass.Submission12
