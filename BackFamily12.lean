import BoxWeight12
import JointParam12

noncomputable section
open Set Real Filter Glass.New12
namespace Glass.Reverse12.Weighted.RateMap
open Green12

/-- A single compact convex auxiliary domain, fixed before the choice
of the full forward parameterization. Marker equality is used only to
test the small base allocation. -/
def BackFamily (γ H : ℝ) : Prop :=
  ∃ ε R₀ L B s : ℝ, 0 < ε ∧ 0 < R₀ ∧ 0 < L ∧ 0 < B ∧ 0 < s ∧ s ≤ 1 ∧
    ∀ {n m : ℕ} {b σ R : ℝ}, 0 < n → 0 < m →
      0 < b → b ≤ ε → σ ∈ Ioc (0:ℝ) s → R₀ ≤ R →
      ∀ᶠ k : ℕ in atTop, n+1 ≤ k ∧
      ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U) (T : Set U),
        IsCompact T ∧ Convex ℝ T ∧ T.Nonempty ∧
        ∀ {j : ℕ} {c : ℝ}, 0 < c →
        ∀ (y : Coupled n j c b T → Locations j n)
          (u : Coupled n j c b T → Fin (n+1) → ℝ × ℝ),
        Continuous u → (∀ v, y v = places v → (∑ r, meshInput k u c b v r) ≤ (σ*b^3)^2) →
        Nonempty (BackUpdate γ b c R (4*b) H B L (meshWidth 0 ((n+1)*k)) 0 n j m T y u)

end Glass.Reverse12.Weighted.RateMap
