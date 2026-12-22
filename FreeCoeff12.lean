import FreeOrder12
import FreeRate12
import Next.SwapColumns
import Next.SwapPayment

noncomputable section
open Set MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x B : ℝ} {L N n : ℕ} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ}




namespace RateMap
open LeafTable Metric
open scoped NNReal


variable {a b δ : ℝ}


variable {X : Type} [TopologicalSpace X]
    {G : X → MeshRun (Fin L) κ ν N n H} {ι : Type} {i : SpeedBand}
    




namespace Rank
abbrev Tags (N : ℕ) := Fin (10*N)

def algebra (γ : ℝ) (H₀ φ : ℝ → ℝ) (S : Finset κ) (τ : κ → ℝ)
    (Z : Fin L → ℝ) (v : SliceState L κ (Tags N)) (t x : ℝ) :=
  let w := meshWidth 0 N
  let Y := meshCenter N
  let A := fun y => stateMatrix γ (sliceProfile γ H₀ φ w Z Y S t v y)
  mixB (A x 0 0) (fun i => sliceQ φ w Y v i x)
    (sliceVelocity γ H₀ φ w Z Y S τ t (pattern H₀ w Z t) t v)
    (sliceField γ H₀ w Z S t v)

def coefficients (γ H : ℝ) (H₀ φ : ℝ → ℝ) (S : Finset κ) (τ : κ → ℝ)
    (Z : Fin L → ℝ) (v : SliceState L κ (Tags N)) (z : ℝ × ℝ)
    (P : (Fin L → ℝ) × (κ → ℝ)) (D : Fin L → κ → ℝ) (j : Tags N) :
    Data L κ (Tags N) :=
  let w := meshWidth 0 N
  let Y := meshCenter N
  let A := fun y => stateMatrix γ (sliceProfile γ H₀ φ w Z Y S z.1 v y)
  let R := algebra γ H₀ φ S τ Z v z.1 z.2
  let Q := slicePayment γ H₀ φ Z (pattern H₀ w Z z.1) z.1 v A z.2
  ⟨P.1,P.2,j,D,sliceColumns γ H₀ φ w Z Y S z.1 v A,
    fun l i => if z ∈ openFrame H then R (la l) (ld i) else 0,
    fun l k => if z ∈ openFrame H then R (la l) (lk k) -
      clipBall (‖R (la l) (lk k)‖/2) (Q l k) else 0,
    fun k i => if z ∈ openFrame H then R (lk k) (ld i) else 0⟩

variable (γ H : ℝ) (H₀ φ : ℝ → ℝ) (S : Finset κ) (τ : κ → ℝ)
    (Z : Fin L → ℝ) (v : SliceState L κ (Tags N)) (π : Chart L)
    (hp : ∀ t i j, groupWeight H₀ (meshWidth 0 N) (Z ∘ π) t i j =
      groupWeight H₀ (meshWidth 0 N) Z t (π i) (π j))
include hp
theorem algebra_perm (t x : ℝ) (i j : Labels (Fin L) κ (Tags N)) :
    algebra γ H₀ φ S τ (Z ∘ π) (swapState π v) t x i j =
      algebra γ H₀ φ S τ Z v t x (swapLabel κ (Tags N) π i) (swapLabel κ (Tags N) π j) := by
  simp only [algebra,mixB,swap_profile γ H₀ φ (meshWidth 0 N) Z (meshCenter N) S t v π (hp t),
    swap_q φ (meshWidth 0 N) (meshCenter N) v π,swap_pattern (hp t),swap_velocity γ H₀ φ (meshWidth 0 N) Z (meshCenter N) S t v π (hp t),
    swap_generator γ H₀ (meshWidth 0 N) Z S t v π (hp t)]

theorem coefficients_perm (z : ℝ × ℝ) (P : (Fin L → ℝ) × (κ → ℝ))
    (D : Fin L → κ → ℝ) (j : Tags N) :
    Reindex π (coefficients γ H H₀ φ S τ Z v z P D j)
      (coefficients γ H H₀ φ S τ (Z ∘ π) (swapState π v) z (P.1 ∘ π,P.2) (D ∘ π) j) := by
  have hU := swap_profile γ H₀ φ (meshWidth 0 N) Z (meshCenter N) S z.1 v π (hp z.1)
  have hm := algebra_perm γ H₀ φ S τ Z v π hp z.1 z.2
  refine ⟨fun _ => rfl,fun _ => rfl,rfl,fun _ _ => rfl,?_,?_,?_,?_⟩
  · intro i
    simp only [coefficients,hU]
    exact swap_columns γ H₀ φ (meshWidth 0 N) Z (meshCenter N) S z.1 v _ π (hp z.1) i
  · intro l i
    simp only [coefficients,hm,swapLabel_la,swapLabel_ld]
  · intro l k
    simp only [coefficients,hm,swapLabel_la,swapLabel_lk,hU,
      swap_payment γ H₀ φ Z z.1 v _ z.2 π hp]
  · intro k i
    simp only [coefficients,hm,swapLabel_lk,swapLabel_ld]
end Rank



end RateMap
end Glass.Reverse12.Weighted

