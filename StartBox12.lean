import BoxMove12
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

variable {p : X → ↥(box L κ (Tags N) H B R)} {z : ℕ → ℝ}

/-- Recenter the principal trial path before taking the passage time.
No initial position is imposed on the compact trial paths. -/
theorem box_hit (hp : Continuous p) (hH : 2048 ≤ H) (i : κ)
    {z y : ℝ} (hz : z ∈ Icc (-1:ℝ) 3) (hy : y ∈ Icc (-1/8:ℝ) (9/8)) :
    ∃ τ : X → ℝ, Continuous τ ∧ ∀ v, τ v ∈ Icc (0:ℝ) H ∧
      let h : 0 ≤ H := by linarith
      let U := fun s => (readBox h p v s).1.2 i
      H/2+32*z + (U (τ v)-U 0) = y := by
  have h : 0 ≤ H := by linarith
  let U := fun v s => (readBox h p v s).1.2 i
  let Y := fun v s => H/2+32*z + (U v s - U v 0)
  have hu : Continuous (Function.uncurry U) :=
    (continuous_apply i).comp (read_cont h hp).fst.snd
  have hY : Continuous (Function.uncurry Y) := continuous_const.add (hu.sub
    (hu.comp' (f := fun t : X × ℝ => (t.1,(0:ℝ))) (by fun_prop)))
  have hsec (v : X) (s t : ℝ) (hs : s ∈ Icc (0:ℝ) H) (ht : t ∈ Icc (0:ℝ) H)
      (hst : s ≤ t) : 3/4 * (t-s) ≤ Y v s - Y v t := by
    have hh := (((p v).property.1.2 i (mem_univ _)).2 ⟨s,hs⟩ ⟨t,ht⟩ hst).1
    simp only at hh
    simp only [Y,U,readBox,slab,projIcc_of_mem h hs,projIcc_of_mem h ht]
    linarith
  have hanti (v : X) : StrictAntiOn (Y v) (Icc 0 H) := by
    intro s hs t ht hst
    linarith [hsec v s t hs ht hst.le]
  have hb (v : X) : y ∈ Icc (Y v H) (Y v 0) := by
    have h₀ : Y v 0 = H/2+32*z := by simp [Y]
    have hh := hsec v 0 H (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    constructor <;> linarith [hy.1,hy.2,hz.1,hz.2]
  obtain ⟨τ,hτ,he⟩ := cell_hit (a := fun _ => y) h hY.continuousOn hanti continuous_const hb
  exact ⟨τ,hτ,fun v => ⟨(he v).1,(he v).2.1⟩⟩

variable (A : Fin L ≃ (Fin n × Tags N) ⊕ LaunchSlot H N)
    (D₀ : κ ≃ Fin n ⊕ LaunchSlot H N)

def assignedY (z : ℕ → ℝ) : Slots L κ N → ℝ :=
  Sum.elim (Sum.elim
    (fun l => Sum.elim (fun q : Fin n × Tags N => meshCenter N q.2)
      (fun j : LaunchSlot H N => launchCenter N j.2) (A l))
    (fun i => Sum.elim (fun k : Fin n => H/2+32*z (k.val+1))
      (fun j : LaunchSlot H N => launchCenter N j.2) (D₀ i))) (fun k => meshCenter N k)

def assignedTime (τ : Fin n × Tags N → X → ℝ) : Slots L κ N → X → ℝ :=
  Sum.elim (Sum.elim
    (fun l => Sum.elim τ (fun (j : LaunchSlot H N) _ => launchTime j.1) (A l))
    (fun i => Sum.elim (fun _ _ => 0) (fun (j : LaunchSlot H N) _ => launchTime j.1) (D₀ i))) (fun _ _ => 0)

theorem Start.scheduled (hp : Continuous p) (hH : 2048 ≤ H) (hN : 0 < N)
    (hz : Glass.Reverse12.Schedule z) :
    ∃ (o : Start L κ N X H) (τ : Fin n × Tags N → X → ℝ),
    (∀ e v, o.place e v = assignedY A D₀ z e) ∧ o.time = assignedTime A D₀ τ ∧
    ∀ q v, τ q v ∈ Icc (0:ℝ) H ∧
      let h : 0 ≤ H := by linarith
      let U := fun s => (readBox h p v s).1.2 (D₀.symm (.inl q.1))
      H/2+32*z (q.1.val+1) + (U (τ q v)-U 0) = meshCenter N q.2 := by
  have hr (i : Fin n) : z (i.val+1) ∈ Icc (-1:ℝ) 3 :=
    ⟨hz.range_lower _ (by omega),hz.range_bound _ (by omega)⟩
  choose τ hc he using fun q : Fin n × Tags N =>
    box_hit hp hH (D₀.symm (.inl q.1)) (hr q.1) (meshCenter_mem hN q.2)
  refine ⟨⟨fun e _ => assignedY A D₀ z e,assignedTime A D₀ τ,fun e => continuous_const,
    ?_,?_,?_⟩,τ,fun _ _ => rfl,rfl,he⟩
  · rintro ((l|i)|k)
    · simp only [assignedTime,Sum.elim_inl]
      cases A l with
      | inl q => exact hc q
      | inr => exact continuous_const
    · simp only [assignedTime,Sum.elim_inl,Sum.elim_inr]
      cases D₀ i <;> exact continuous_const
    exact continuous_const
  · have hm (k : Tags N) : |meshCenter N k| ≤ 3/4*H := by
      obtain ⟨a,b⟩ := meshCenter_mem hN k
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hl (k : Fin (24*N)) : |launchCenter N k| ≤ 3/4*H := by
      obtain ⟨a,b⟩ := launchCenter_mem k
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rintro ((l|i)|k) v
    · simp only [assignedY,Sum.elim_inl]
      cases A l with
      | inl q => exact hm q.2
      | inr j => exact hl j.2
    · simp only [assignedY,Sum.elim_inl,Sum.elim_inr]
      cases D₀ i with
      | inl j =>
        obtain ⟨a,b⟩ := hr j
        simp only [Sum.elim_inl]
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      | inr j => exact hl j.2
    exact hm k
  · have h0 : (0:ℝ) ∈ Icc 0 H := left_mem_Icc.mpr (by linarith)
    have hl (j : LaunchSlot H N) := Ico_subset_Icc_self (launchTime_mem (mesh_width_pos 0 hN) j.1)
    rintro ((l|i)|k) v
    · simp only [assignedTime,Sum.elim_inl]
      cases A l with
      | inl q => exact (he q v).1
      | inr j => exact hl j
    · simp only [assignedTime,Sum.elim_inl,Sum.elim_inr]
      cases D₀ i with
      | inl => exact h0
      | inr j => exact hl j
    exact h0




end RateMap
end Glass.Reverse12.Weighted

