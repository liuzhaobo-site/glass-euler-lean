import Next.TieRate
import Next.ActualFamily

/-! §8.4. The explicit vector field, including its spatial integrals,
intertwines on every common chamber, even off solution paths. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H c b : ℝ} {N n : ℕ} {σ ρ : Order H N n}
    {x : Domain H c b N n}

theorem tie_sample (γ : ℝ) (H₀ φ : ℝ → ℝ)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (hN : 0 < N)
    (h : x ∈ chamber σ) (k : x ∈ chamber ρ)
    (j : LaunchBatch H N) (y : EState H N n) (t : ℝ) (v : EState H N n) :
    let A := actualFields γ H c b H₀ φ n hN
    let π := relabel σ ρ
    sampled H₀ hw (A ρ) j ⟨x,k⟩ (swapState π y) t (swapState π v) =
      swapState π (sampled H₀ hw (A σ) j ⟨x,h⟩ y t v) := by
  intro A π
  let Z := leftStart σ ⟨x,h⟩
  let w := meshWidth 0 N
  let Y := meshCenter N
  let S := principalSet H N n
  let P := pattern H₀ w Z t
  let τ := (TrialLabels.table H N n).time
  have hp := swap_weights h k H₀ w t
  dsimp only [A,sampled,sampledField,actualFields,withCentres,centreField,cellSources,
    cellSource,actualBooks]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · funext l
    rw [swap_start h k,swap_pattern hp]
    exact swap_left γ H₀ φ w Z Y S t v π hp P l
  · rw [swap_start h k]
    exact swap_right γ H₀ φ w Z Y S t v π hp τ (launchTime j)
  · funext i
    exact integral_congr_ae (Filter.Eventually.of_forall fun z =>
      tie_rate γ H₀ φ hN h k j (atLaunch H₀ hw j y) t v z i)
  · rw [swap_start h k,swap_pattern hp]
    exact swap_flux γ H₀ φ w Z Y S t v π hp τ (launchTime j) P

theorem actual_intertwines (γ : ℝ) (H₀ φ : ℝ → ℝ)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (hN : 0 < N)
    (h : x ∈ chamber σ) (k : x ∈ chamber ρ) :
    let A := actualFields γ H c b H₀ φ n hN
    Intertwines H₀ hw (A σ) (A ρ) ⟨x,h⟩ ⟨x,k⟩ :=
  fun j => Filter.Eventually.of_forall fun t y v => tie_sample γ H₀ φ hw hN h k j y t v

theorem actual_ties (γ : ℝ) (H₀ φ : ℝ → ℝ)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (hN : 0 < N) (u : States H c b N n) :
    ActualTies γ H₀ φ hw hN u := by
  intro σ ρ x h k j
  filter_upwards [actual_intertwines γ H₀ φ hw hN h k j] with t ht
  exact ht _ _

end Glass.LeafTable
