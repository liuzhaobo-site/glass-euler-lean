import Next.SwapProfile
import Next.TieBlend

/-! §8.4. Pointwise changes of the launch step, data and cut pattern. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H c b : ℝ} {N n : ℕ} {σ ρ : Order H N n}
    {x : Domain H c b N n}

theorem swap_start (h : x ∈ chamber σ) (k : x ∈ chamber ρ) :
    leftStart ρ ⟨x,k⟩ = leftStart σ ⟨x,h⟩ ∘ relabel σ ρ := by
  funext i
  simp [leftStart,relabel]

theorem swap_weights (h : x ∈ chamber σ) (k : x ∈ chamber ρ)
    (H₀ : ℝ → ℝ) (w t : ℝ) (i j : Fin (count H N n)) :
    groupWeight H₀ w (leftStart σ ⟨x,h⟩ ∘ relabel σ ρ) t i j =
      groupWeight H₀ w (leftStart σ ⟨x,h⟩) t (relabel σ ρ i) (relabel σ ρ j) := by
  rw [← swap_start h k]
  exact tie_groupWeight x.2.val.1.1 σ ρ h k H₀ w t i j

theorem swap_pattern {L : ℕ} {H₀ : ℝ → ℝ} {w t : ℝ} {Z : Fin L → ℝ}
    {π : Equiv.Perm (Fin L)}
    (hp : ∀ i j, groupWeight H₀ w (Z ∘ π) t i j = groupWeight H₀ w Z t (π i) (π j)) :
    pattern H₀ w (Z ∘ π) t = fun i j => pattern H₀ w Z t (π i) (π j) := by
  funext i j
  simp only [pattern,hp]

theorem swap_atLaunch (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (j : LaunchBatch H N) (z : EState H N n) (π : Order H N n) :
    atLaunch H₀ hw j (swapState π z) = atLaunch H₀ hw j z := rfl

end Glass.LeafTable
