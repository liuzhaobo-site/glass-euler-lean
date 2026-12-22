import MovedRun12
import BoxLayout12
import StartBox12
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




variable {R : ℝ≥0}

open Layout

/-- Choose constants and a compact convex domain before any family of weights, 
including families that depend on the entire trial. At a fixed trial each
target actually passes its assigned principal at the prescribed mesh center. -/
theorem select_box (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hh : 2048 ≤ H) :
    ∃ ρ d C K D V δ a E ε : ℝ,
    Constants γ ρ d C K D V δ a E ∧ D * (K * (C*d + ρ) + d + d) ≤ 1/4 ∧
    0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ N : ℕ, ∀ hN : 0 < N, ∃ R : ℝ≥0,
    ∀ {n L : ℕ} {κ : Type} [Fintype κ]
      (A : Fin L ≃ (Fin n × Tags N) ⊕ LaunchSlot H N)
      (D₀ : κ ≃ Fin n ⊕ LaunchSlot H N),
    let M := plan A D₀
    let hH : 0 < H := by linarith
    let T := box L κ (Tags N) H (8*b) R
    IsCompact T ∧ Convex ℝ T ∧ T.Nonempty ∧
    ∀ {X : Type} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X]
      {p : X → ↥T} {W : X → Tags N → ℝ} {z : ℕ → ℝ} {σ : ℝ},
    Continuous p → Continuous W → (∀ v i, 0 ≤ W v i) → Glass.Reverse12.Schedule z →
    σ ∈ Ioc (0:ℝ) 1 →
    meshWidth 0 N ≤ launchResolution n →
    let initial := fun e v => Seeds.initial A D₀ b σ z (W v) e
    ∃ move u A₀ o, ∃ τ : Fin n × Tags N → X → ℝ,
      Moved γ ρ d b H₀ φ M hH hN (designated A D₀) initial o p move u A₀ ∧
      (∀ v e, 0 ≤ initial e v) ∧ (∀ e v, o.place e v = assignedY A D₀ z e) ∧
      o.time = assignedTime A D₀ τ ∧ ∀ q v, τ q v ∈ Icc (0:ℝ) H ∧
      (move v = p v →
        (u v (τ q v)).1.1 (A.symm (.inl q)) = meshCenter N q.2 ∧
        (u v (τ q v)).1.2 (D₀.symm (.inl q.1)) = meshCenter N q.2) := by
  have hH : 0 < H := by linarith
  obtain ⟨ρ,d,C,K,D,V,δ,a,E,W₀,F,ε,hr,hq,hε,hs⟩ := reserve_constants hg hH.le
  refine ⟨ρ,d,C,K,D,V,δ,a,E,ε,hr,hq,hε,?_⟩
  intro b hb N hN
  obtain ⟨h,hcost,hσ⟩ := hs b hb
  have hb₀ := hb.1
  obtain ⟨R,hR⟩ := cap_exists hr hg hc hφ hH hN (by positivity : 0 ≤ 8*b)
  refine ⟨R,?_⟩
  intro n L κ _ A D₀ M _ T
  obtain ⟨h₁,h₂,h₃⟩ := box_geometry L κ (Tags N) H (by positivity : 0 ≤ 8*b) R
  refine ⟨h₁,h₂,h₃,?_⟩
  intro X _ _ _ p W z σ hp hW hn hz hv hf initial
  obtain ⟨o,τ,ho,ht,hpass⟩ := Start.scheduled A D₀ hp hh hN hz
  have hi (v : X) := Seeds.three A D₀ (hn v) hb₀ hv.1 hz hN (hσ σ ⟨hv.1.le,hv.2⟩)
  have hf' : meshWidth 0 N ≤ launchResolution (Fintype.card (first D₀)) := by
    rw [principals]
    exact hf
  obtain ⟨move,u,A₀,g⟩ := make_move hr hq hb₀ h hcost hg hc hφ hH M hN (designated A D₀) (binary A D₀) hf' hR hp
    o initial (Seeds.continuous hb₀ hv.1 A D₀ z hW hn) (fun v => (hi v).1) (fun v => (hi v).2)
  refine ⟨move,u,A₀,o,τ,g,fun v => (hi v).1,ho,ht,?_⟩
  intro q v
  obtain ⟨hq,he⟩ := hpass q v
  refine ⟨hq,fun hfix => ?_⟩
  have m (s) (hs : s ∈ Icc (0:ℝ) H) := g.coord hfix s hs
  constructor
  · rw [(m _ hq).1]
    simp [nextPath,ho,ht,assignedY,assignedTime,la]
  have hs := (m _ (left_mem_Icc.mpr hH.le)).2.1 (D₀.symm (.inl q.1))
  simp [nextPath,ho,ht,assignedY,assignedTime,ld] at hs
  dsimp only at he
  rw [(g.same v 0).1] at hs
  rw [(g.same v (τ q v)).1]
  rw [hs] at he
  linarith only [he]




end RateMap
end Glass.Reverse12.Weighted

