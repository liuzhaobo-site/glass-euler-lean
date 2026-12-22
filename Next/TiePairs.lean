import Next.SwapContext
import Next.SwapVelocity
import Next.SwapPayment
import Next.SwapColumns
import Next.SwapChosen

/-! §8.4. At a sorting tie, all three coefficient arrays are compatible
with the coordinate change, for every evaluation state. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H c b : ℝ} {N n : ℕ} {σ ρ : Order H N n}
    {x : Domain H c b N n}

theorem tie_pairs (γ : ℝ) (H₀ φ : ℝ → ℝ) (h : x ∈ chamber σ) (k : x ∈ chamber ρ)
    (j : LaunchBatch H N) (y : LaunchWeights N (TrialLabels H N n)) (t : ℝ)
    (v : EState H N n) (d : Fin (10*N)) (z : ℝ) :
    actualPairs γ H₀ φ c b ρ j (pattern H₀ (meshWidth 0 N) (leftStart ρ ⟨x,k⟩) t)
      ⟨x,k⟩ y t (swapState (relabel σ ρ) v) d z =
    swapPairs (relabel σ ρ) (actualPairs γ H₀ φ c b σ j
      (pattern H₀ (meshWidth 0 N) (leftStart σ ⟨x,h⟩) t) ⟨x,h⟩ y t v d z) := by
  let Z := leftStart σ ⟨x,h⟩
  let π := relabel σ ρ
  let w := meshWidth 0 N
  let Y := meshCenter N
  let S := principalSet H N n
  let P := pattern H₀ w Z t
  let A := fun u => stateMatrix γ (sliceProfile γ H₀ φ w Z Y S t v u)
  have hp := swap_weights h k H₀ w t
  have hu : slicePayment γ H₀ φ (Z ∘ π) (pattern H₀ w (Z ∘ π) t) t (swapState π v) A z =
      slicePayment γ H₀ φ Z P t v A z ∘ π :=
    funext fun l => funext (swap_payment γ H₀ φ Z t v A z π (swap_weights h k H₀ w) l)
  unfold actualPairs
  dsimp only
  rw [swap_start h k,swap_profile γ H₀ φ w Z Y S t v π hp,hu,swap_pattern hp]
  rw [funext (swap_columns γ H₀ φ w Z Y S t v A π hp),
    funext (swap_generator γ H₀ w Z S t v π hp),
    funext (swap_velocity γ H₀ φ w Z Y S t v π hp (TrialLabels.table H N n).time (launchTime j) P),
    funext fun i => congrFun (swap_q φ w Y v π i) z]
  exact swap_chosen σ ρ j y d (A z 0 0) (fun i => sliceQ φ w Y v i z)
    (sliceVelocity γ H₀ φ w Z Y S (TrialLabels.table H N n).time (launchTime j) P t v)
    (sliceField γ H₀ w Z S t v) (sliceColumns γ H₀ φ w Z Y S t v A)
    (slicePayment γ H₀ φ Z P t v A z)

end Glass.LeafTable
