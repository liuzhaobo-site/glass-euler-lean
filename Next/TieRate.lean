import Next.TiePairs

/-! §8.4. Closed cell membership and the time cutoff do not
distinguish two orderings of the same launch data. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H c b : ℝ} {N n : ℕ} {σ ρ : Order H N n}
    {x : Domain H c b N n}

theorem tie_rate (γ : ℝ) (H₀ φ : ℝ → ℝ) (hN : 0 < N)
    (h : x ∈ chamber σ) (k : x ∈ chamber ρ)
    (j : LaunchBatch H N) (y : LaunchWeights N (TrialLabels H N n)) (t : ℝ)
    (v : EState H N n) (z : ℝ) (i : FieldLabel H N n) :
    (actualBook γ H₀ φ c b ρ hN j (pattern H₀ (meshWidth 0 N) (leftStart ρ ⟨x,k⟩) t)
      ⟨x,k⟩ y t (swapState (relabel σ ρ) v) z).rate i =
    (actualBook γ H₀ φ c b σ hN j (pattern H₀ (meshWidth 0 N) (leftStart σ ⟨x,h⟩) t)
      ⟨x,h⟩ y t v z).rate (swapLabel _ _ (relabel σ ρ) i) := by
  unfold actualBook pairBook routedField trimPairs
  rw [← swap_rate σ ρ]
  split
  · split
    · rw [tie_pairs γ H₀ φ h k]
    · rfl
  · rfl

end Glass.LeafTable
