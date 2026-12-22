import FreeCoeff12
import SolveParam12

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
    



variable {ρ d C K D : ℝ} {u : X → ℝ → SliceState L κ ν}
    {Y : ν → ℝ} {Z₀ : X → Fin L → ℝ}



open Rank
variable {A₀ : ℝ≥0} {J : Finset (Fin L)}

theorem Inputs.reindex (g : Inputs γ ρ d H u A₀) (σ : Chart L) :
    Inputs γ ρ d H (branch u σ) (‖swapState (κ := κ) (ν := ν) σ‖₊ * A₀) := by
  refine ⟨Rank.domain γ u g.toDomain σ,fun v => ?_,fun v l => g.plus v (σ l),g.minus,?_⟩
  · exact (swapState (κ := κ) (ν := ν) σ).lipschitz.comp_lipschitzOnWith (g.lip v)
  intro v t ht
  refine le_trans (le_of_eq ?_) (g.running v t ht)
  exact Equiv.sum_comp (swapLabel κ ν σ)
    (fun e => runningMass (fun s => max ((u v s).2.1 e) 0) t)

namespace Rank
variable {u : X → ℝ → SliceState L κ (Tags N)}
    (γ : ℝ) (H₀ φ : ℝ → ℝ) (M : Schedule H N S J) (hN : 0 < N)
    (flags : Fin L → κ → ℝ)

def localData (u : X → ℝ → SliceState L κ (Tags N))
    (σ : Chart L) (v : X) (z : ℝ × ℝ) :=
  let P := M.routing hN H₀ (fun i t => (u v t).1.2 i) z
  coefficients γ H H₀ φ S M.d.time (initialCenters u v ∘ σ)
    (swapState σ (u v z.1)) z (P.1 ∘ σ,P.2) (flags ∘ σ) (localIndex hN z.2)

def charge (u : X → ℝ → SliceState L κ (Tags N)) (e : Labels (Fin L) κ (Tags N))
    (σ : Chart L) (v : X) (z : ℝ × ℝ) :=
  (localData γ H₀ φ M hN flags u σ v z).book.jointRate ((swapLabel κ (Tags N) σ).symm e)
omit [TopologicalSpace X] in
theorem charge_tie (e : Labels (Fin L) κ (Tags N)) {σ π : Chart L} {v : X}
    (h : v ∈ sector (initialCenters u) σ) (k : v ∈ sector (initialCenters u) π)
    (z : ℝ × ℝ) :
    charge γ H₀ φ M hN flags u e π v z = charge γ H₀ φ M hN flags u e σ v z := by
  let P := M.routing hN H₀ (fun i t => (u v t).1.2 i) z
  have h₁ (f : Fin L → ℝ) : f ∘ π = (f ∘ σ) ∘ between σ π := starts_between f σ π
  have h₂ : flags ∘ π = (flags ∘ σ) ∘ between σ π := by
    funext l
    simp [between]
  have hr := coefficients_perm γ H H₀ φ S M.d.time (initialCenters u v ∘ σ)
    (swapState σ (u v z.1)) (between σ π) (weights h k H₀ (meshWidth 0 N))
    z (P.1 ∘ σ,P.2) (flags ∘ σ) (localIndex hN z.2)
  have he := hr.rate ((swapLabel κ (Tags N) π).symm e)
  rw [label_between] at he
  unfold charge localData
  dsimp only
  rw [h₁ (initialCenters u v),state_between _ σ π,h₂,h₁ P.1]
  exact he

end Rank


end RateMap
end Glass.Reverse12.Weighted

