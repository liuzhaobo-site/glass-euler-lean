import Paper.Defs.Euler
/-! Directional variation on an open rectangle, expressed via
interior translations. No representative on either edge enters. -/
noncomputable section
open Set Real MeasureTheory
namespace Glass.EntropyLocal12

def PressureTV (γ L T : ℝ) (U : Path) (J : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h < L →
    (∫ t, ∫ x, |log (pressure γ (U t (x+h))) - log (pressure γ (U t x))|
      ∂dx (L-h) ∂dx T) ≤ h*J

def LocalGain (γ : ℝ) (p : State) (r C : ℝ) : Prop :=
  ∀ L T ρ J : ℝ, 0 < L → 0 < T → 0 < ρ → ρ ≤ r → 0 ≤ J →
    ∀ U, Admissible γ L T U → Budget L T p ρ U → PressureTV γ L T U J →
      (∫ x, entropy γ (U T x)-entropy γ (U 0 x) ∂dx L) ≤ C*ρ^2*J

end Glass.EntropyLocal12

