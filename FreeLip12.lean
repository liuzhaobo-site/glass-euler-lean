import FreeJoint12
import UpdateLip12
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
    




open Rank
variable {ρ d C K D : ℝ} {A₀ : ℝ≥0} {J : Finset (Fin L)}
    {u : X → ℝ → SliceState L κ (Tags N)}



/-- Chosen prior to the parameter space or its Lipschitz constants. -/
def Cap (γ ρ d H B : ℝ) (H₀ φ : ℝ → ℝ) (N : ℕ) (R : ℝ≥0) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] {L : ℕ} {κ : Type} [Fintype κ]
    {S : Finset κ} {J : Finset (Fin L)} {A₀ : ℝ≥0} {u : X → ℝ → SliceState L κ (Tags N)},
    Inputs γ ρ d H u A₀ → ∀ (M : Schedule H N S J) (hN : 0 < N) (flags : Fin L → κ → ℝ),
    (∀ l i, flags l i = 0 ∨ flags l i = 1) →
    meshWidth 0 N ≤ launchResolution (Fintype.card S) →
    ∀ (v : X), (∑ e, runningMass (fun s => max ((u v s).2.1 e) 0) H) ≤ B →
    ∀ e initial back, LipschitzOnWith R (clipped H back initial
      (fun y => charge γ H₀ φ M hN flags u e (Tuple.sort (initialCenters u y)) y) v)
      (Icc (0:ℝ) H)

theorem cap_exists (hr : Constants γ ρ d C K D V δ a b)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hH : 0 < H) (hN : 0 < N) (hB : 0 ≤ B) :
    ∃ R, Cap γ ρ d H B H₀ φ N R := by
  obtain ⟨R,hR⟩ := uniform_cap hg hc hφ hN hH.le hB hr.calibrated
  refine ⟨R,?_⟩
  intro X _ _ L κ _ S J A₀ u g M hN flags hd hf v htotal e initial back
  let σ := Tuple.sort (initialCenters u v)
  let π := swapLabel κ (Tags N) σ
  let hw := mesh_width_pos 0 hN
  let book := fun (_ : X) (_ _ : ℝ) => Classical.choice (storage M hH hN)
  let G := (g.reindex σ).run H₀ hφ hw (meshCenter N) S M.d.time book 0
  have hrun : (∑ e, runningMass (fun s => max ((branch u σ v s).2.1 e) 0) H) ≤ B :=
    (Equiv.sum_comp π (fun e => runningMass (fun s => max ((u v s).2.1 e) 0) H)).trans_le htotal
  have hb : bandsMass (G v).a (G v).d (G v).k H ≤ B := by
    simp only [Fintype.sum_sum_type] at hrun
    exact hrun
  have hdata := (g.reindex σ).trial H₀ hφ hw (meshCenter N) S M.d.time book hr hg hc 0
  have h := hR (D := flags ∘ σ) hdata (fun l i => hd (σ l) i)
    hf (Equiv.refl _) (ranked M σ) v hb (fun l => rfl) (fun i => rfl) (π.symm e) initial back
  have he (z : ℝ × ℝ) := g.rank_run H₀ hφ hw M hN flags book 0 σ v z
  dsimp only at he
  have heq : clipped H back initial (fun y z =>
      (meshData γ (G y) H₀ (Equiv.refl _) (ranked M σ) hN (flags ∘ σ) z).book.jointRate
        (π.symm e)) v =
      clipped H back initial (fun y => charge γ H₀ φ M hN flags u e
        (Tuple.sort (initialCenters u y)) y) v := by
    funext t
    simp only [clipped,G,he]
    <;> rfl
  rw [← heq]
  exact h




end RateMap
end Glass.Reverse12.Weighted

