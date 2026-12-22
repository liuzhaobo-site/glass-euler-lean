import Paper.Sections.Attach
import Paper.Sections.Reduction
import Paper.Sections.Attain
import Paper.Sections.ContactLimit
import Paper.Sections.ReverseTarget

namespace Glass

/-- Physical time on both pieces, including the second piece. -/
def Matched (γ L T H ρ δ : ℝ) (p : State) (f : Profile) : Prop :=
  ∃ U V, Admissible γ L T U ∧ Admissible γ L H V ∧
    Budget L T p ρ U ∧ Budget L H p ρ V ∧
    EntropyBudget γ L T p δ U ∧ EntropyBudget γ L H p δ V ∧
    SliceEq L (U 0) f ∧ ContactMatch γ L (U T) (V 0) ∧ SliceEq L (V H) (const p)

def MatchedControl : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ c C b₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < b₀ ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ j : ℕ, 1 ≤ j → j * b^2 ≤ c →
    ∀ f : Profile, Near 1 (reference γ) (c*j*b^3) f →
    ∃ T H, 0 < T ∧ 0 < H ∧ T ≤ C*j ∧ H ≤ C ∧
      Matched γ 1 T H (C*b) (C*j*b^3) (reference γ) f

end Glass
