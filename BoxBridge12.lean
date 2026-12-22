import BoxFixed12
import SelectBox12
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



open Rank Layout

/-- The domain is chosen before the family of incoming weights. At a fixed
input the same mesh run gives both the entropy sample and the reverse
balance. The two acoustic equalities read unsorted trial coordinates. -/
theorem box_bridge (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hH : 2048 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ N : ℕ, 0 < N → ∃ R : ℝ≥0,
    ∀ {m L : ℕ} {κ : Type} [Fintype κ]
      (A : Fin L ≃ (Fin m × Tags N) ⊕ LaunchSlot H N)
      (D₀ : κ ≃ Fin m ⊕ LaunchSlot H N),
    let T := box L κ (Tags N) H (8*b) R
    IsCompact T ∧ Convex ℝ T ∧ T.Nonempty ∧
    ∀ {X : Type} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X]
      {p : X → ↥T} {W : X → Tags N → ℝ} {z : ℕ → ℝ} {σ : ℝ},
    Continuous p → Continuous W → (∀ v i, 0 ≤ W v i) → Glass.Reverse12.Schedule z →
    σ ∈ Ioc (0:ℝ) 1 → meshWidth 0 N ≤ routeResolution H m →
    let hh : 0 ≤ H := by linarith
    ∃ (move : X → ↥T) (star : X → Profile), Continuous move ∧
      (∀ k, Continuous (fun v => midSamples k (entropy γ ∘ star v))) ∧
      ∀ v, move v = p v →
      ∃ (F : MeshRun (Fin L) κ (Tags N) N 0 H) (perm : Equiv.Perm (Fin L)),
      star v = F.U H ∧
      Fixed γ (4*b) F H₀ φ (Equiv.refl _) (first D₀) (meshCenter N)
        (labels (second A) perm) (ranked (plan A D₀) perm) (designated A D₀ ∘ perm) ∧
      F.Observables γ ∧ bandsMass F.a F.d F.k H ≤ 4*b ∧
      (∀ s l, |F.v s (la l)-1| ≤ 1/4) ∧ (∀ s i, |F.v s (ld i)+1| ≤ 1/4) ∧
      (∀ t ∈ Icc 0 H, ∀ j, (readBox hh p v t).2.1 (la (perm j)) = F.a.m j t) ∧
      (∀ t ∈ Icc 0 H, ∀ j, (readBox hh p v t).1.1 (perm j) = F.a.X j t) ∧
      (∀ t j, F.d.X j t = (readBox hh p v t).1.2 j) ∧
      (∀ j : Fin m, F.d.X (D₀.symm (.inl j)) 0 = H/2+32*z (j.val+1)) ∧
      (∀ j : Fin m, F.d.m (D₀.symm (.inl j)) 0 = b/((j.val:ℝ)+1)^2) ∧
      (∀ q : Fin m × Tags N, F.a.m (perm.symm (A.symm (.inl q))) 0 =
        targetMass b σ (∑ i, W v i) (W v q.2) (meshCenter N q.2) z (q.1.val+1)) ∧
      (∀ q : Fin m × Tags N, ∃ t ∈ Icc 0 H,
        F.a.X (perm.symm (A.symm (.inl q))) t = meshCenter N q.2 ∧
        F.d.X (D₀.symm (.inl q.1)) t = meshCenter N q.2) := by
  obtain ⟨ρ,d,C,K,D,V,δ,a,E,ε,hr,hq,hε,h⟩ := select_box hg hc hφ hH
  refine ⟨min ε (1/48),by positivity,?_⟩
  intro b hb N hN
  obtain ⟨R,hR⟩ := h b ⟨hb.1,hb.2.trans (min_le_left _ _)⟩ N hN
  refine ⟨R,?_⟩
  intro m L κ _ A D₀ T
  obtain ⟨hco,hcv,hne,hm⟩ := hR A D₀
  refine ⟨hco,hcv,hne,?_⟩
  intro X _ _ _ p W z σ hp hW hn hz hσ hf hh
  have hf₁ := (le_min_iff.mp hf).1
  obtain ⟨move,u,A₀,o,times,g,hi,ho,ht,he⟩ := hm hp hW hn hz hσ hf₁
  let star := fun v => freeProfile γ H₀ φ (meshWidth 0 N) (initialCenters u) (meshCenter N)
      (first D₀) u v H
  refine ⟨move,star,g.cont,g.star,?_⟩
  intro v hv
  have hf₂ : meshWidth 0 N ≤ launchResolution (Fintype.card (first D₀)) := by
    rw [principals]
    exact hf₁
  obtain ⟨q,hreg⟩ := g.register hφ hc hf₂ v
  obtain ⟨hobs,_,_,hleft,hright⟩ := g.facts (v := v) hφ q hr hg hc hq
  have hfix := g.fixed hφ q hv (hi v) ho ht hH hz
    (fun j => ⟨(he j v).1,(he j v).2 hv⟩) hr hg hc hf (hb.2.trans (min_le_right _ _)) hq hreg
  have hout (t) := g.readout (v := v) hφ q t
  refine ⟨g.run hφ q v,Moved.order u v,(hout H).1.symm,hfix,hobs,
    g.budget hφ q hv _ (right_mem_Icc.mpr hh),hleft,hright,
    fun t _ l => ((hout t).2.2.2 l).symm,fun t _ l => ((hout t).2.1 l).symm,
    fun t => (hout t).2.2.1,g.principal_position hφ q hv ho ht,
    g.principal_zero hφ q hv (hi v),g.target_zero hφ q hv (hi v),?_⟩
  intro j
  obtain ⟨hj,hj'⟩ := he j v
  refine ⟨times j v,hj,?_,(hj' hv).2⟩
  change (u v (times j v)).1.1 (Moved.order u v ((Moved.order u v).symm (A.symm (.inl j)))) = _
  rw [Equiv.apply_symm_apply]
  exact (hj' hv).1




end RateMap
end Glass.Reverse12.Weighted

