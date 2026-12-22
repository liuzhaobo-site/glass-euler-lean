import FreeLip12
import BoxCoordinates12
import PathReserve12
import FreeStar12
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
abbrev Slots (L : ℕ) (κ : Type) (N : ℕ) := Labels (Fin L) κ (Tags N)

structure Start (L : ℕ) (κ : Type) (N : ℕ) (X : Type) [TopologicalSpace X] (H : ℝ) where
  place : Slots L κ N → X → ℝ
  time : Slots L κ N → X → ℝ
  center : ∀ e, Continuous (place e)
  clock : ∀ e, Continuous (time e)
  bound : ∀ e v, |place e v| ≤ 3/4*H
  interval : ∀ e v, time e v ∈ Icc (0:ℝ) H

def nextMass (γ : ℝ) (H₀ φ : ℝ → ℝ) (M : Schedule H N S J) (hN : 0 < N)
    (flags : Fin L → κ → ℝ) (u : X → ℝ → SliceState L κ (Tags N))
    (initial : Slots L κ N → X → ℝ) (v : X) (e : Slots L κ N) :=
  clipped H (backward J e) (initial e)
    (fun y => charge γ H₀ φ M hN flags u e (Tuple.sort (initialCenters u y)) y) v

def nextPath (γ : ℝ) (H₀ φ : ℝ → ℝ) (M : Schedule H N S J)
    (u : X → ℝ → SliceState L κ (Tags N)) (o : Start L κ N X H) (v : X)
    (e : Slots L κ N) (t : ℝ) :=
  o.place e v + ∫ s in o.time e v..t, freeSpeed γ H₀ φ (meshWidth 0 N)
    (initialCenters u) (meshCenter N) S M.d.time u v s e

/-- Exact simultaneous update, before choosing a fixed point. -/
structure Moved (γ ρ d b : ℝ) (H₀ φ : ℝ → ℝ) (M : Schedule H N S J)
    (hH : 0 < H) (hN : 0 < N) (flags : Fin L → κ → ℝ)
    (initial : Slots L κ N → X → ℝ) (o : Start L κ N X H)
    (p move : X → ↥(box L κ (Tags N) H (8*b) R))
    (u : X → ℝ → SliceState L κ (Tags N)) (A₀ : ℝ≥0) : Prop where
  cont : Continuous move
  inputs : Inputs γ ρ d H u A₀
  same : ∀ v t, (u v t).1 = (readBox hH.le p v t).1 ∧
    (u v t).2.1 = (readBox hH.le p v t).2.1
  mean : ∀ v t, t ∈ Icc (0:ℝ) H → (u v t).2.2 = stateMatrix γ (reference γ) +
    ∫ s in (0:ℝ)..t, freeMean γ H₀ φ (meshWidth 0 N) (initialCenters u)
      (meshCenter N) S M.d.time u v s (u v s).2.2
  acoustic : ∀ v (t : Window H),
    (∀ i, (move v).val.1.1 i t = nextPath γ H₀ φ M u o v (la i) t) ∧
    ∀ i, -(move v).val.1.2 i t = nextPath γ H₀ φ M u o v (ld i) t
  mass : ∀ v e (t : Window H), (move v).val.2 e t = nextMass γ H₀ φ M hN flags u initial v e t
  cost : ∀ v t, t ∈ Icc (0:ℝ) H →
    (∑ e, runningMass (nextMass γ H₀ φ M hN flags u initial v e) t) ≤ 4*b
  star : ∀ n, Continuous (fun v => midSamples n (entropy γ ∘
    freeProfile γ H₀ φ (meshWidth 0 N) (initialCenters u) (meshCenter N) S u v H))


theorem make_move [FirstCountableTopology X] [CompactSpace X]
    {E F W : ℝ} (hr : Constants γ ρ d C K D V δ a E)
    (hq : D * (K * (C*d + ρ) + d + d) ≤ 1/4)
    (hb : 0 < b) (h : MeanBounds γ ρ d H (8*b) W F)
    (hcost : 24 * spendCoeff (baseH γ) E * (4*b)^2 ≤ b)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hH : 0 < H) (M : Schedule H N S J) (hN : 0 < N) (flags : Fin L → κ → ℝ)
    (hd : ∀ l i, flags l i = 0 ∨ flags l i = 1)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (cap : Cap γ ρ d H (8*b) H₀ φ N R)
    {p : X → ↥(box L κ (Tags N) H (8*b) R)} (hp : Continuous p)
    (o : Start L κ N X H) (initial : Slots L κ N → X → ℝ)
    (hinit : ∀ e, Continuous (initial e)) (hpos : ∀ v e, 0 ≤ initial e v)
    (hseed : ∀ v, (∑ e, initial e v) ≤ 3*b) :
    ∃ move u A₀, Moved γ ρ d b H₀ φ M hH hN flags initial o p move u A₀ := by
  have g := read_coordinates hH hp
  obtain ⟨u,A₀,hu,he,hm,update⟩ := g.common h hr hg hc hφ hH M hN flags hd hf
  have hrun (v) : (∑ e, runningMass (fun s => max ((u v s).2.1 e) 0) H) ≤ 8*b := by
    simp only [fun s => (he v s).2]
    exact g.running v _ (right_mem_Icc.mpr hH.le)
  have hbudget (v t) (ht : t ∈ Icc (0:ℝ) H) :
      (∑ e, runningMass (nextMass γ H₀ φ M hN flags u initial v e) t) ≤ 4*b :=
    hu.reserve (T := 4*b) hr hg hc hφ hH M hN flags hd hf v ht
      ((hrun v).trans (by linarith)) initial (hpos v)
      ((hseed v).trans (by linarith)) (by linarith only [hcost]) (backward J)
  choose U P hUP using fun e => update e (backward J e) (initial e) (o.place e)
    (o.time e) (hinit e) (o.center e) (o.clock e)
  let m (v : X) : BoxSpace L κ (Tags N) H :=
    ((fun i => P (la i) v,fun j => -P (ld j) v),fun e => U e v)
  have mc : Continuous m := ((continuous_pi fun i => (P (la i)).continuous).prodMk
    (continuous_pi fun i => (P (ld i)).continuous.neg)).prodMk
    (continuous_pi fun e => (U e).continuous)
  have hw := mesh_width_pos 0 hN
  have mv (v : X) : m v ∈ box L κ (Tags N) H (8*b) R := by
    obtain ⟨meas,left,right⟩ := hu.toDomain.freeQuarter hr.toSpeedRange hg hq hc hφ hw
      (initialCenters u) (meshCenter N) S M.d.time v
    refine ⟨⟨fun i _ => advance_right (o.bound (la i) v) (o.interval (la i) v)
      (meas (la i)) (left i) (fun t => (hUP (la i) v t).2),
      fun i _ => advance_left (o.bound (ld i) v) (o.interval (ld i) v)
      (meas (ld i)) (right i) (fun t => (hUP (ld i) v t).2)⟩,?_⟩
    refine put_mass hH.le (f := nextMass γ H₀ φ M hN flags u initial v)
      (fun e => cap hu M hN flags hd hf v (hrun v) e (initial e) (backward J e))
      (fun _ _ _ => le_max_right _ _) (fun e t => (hUP e v t).1) ?_
    exact (hbudget v H (right_mem_Icc.mpr hH.le)).trans (by linarith)
  refine ⟨fun v => ⟨m v,mv v⟩,u,A₀,mc.subtype_mk _,hu,he,hm,
    fun v t => ⟨fun i => (hUP (la i) v t).2,fun i => ?_⟩,
    fun v e t => (hUP e v t).1,hbudget,
    hu.toDomain.star hr.toSpeedRange hg hc hφ hw hu.centers (meshCenter N) S H⟩
  exact (neg_neg _).trans (hUP (ld i) v t).2



end RateMap
end Glass.Reverse12.Weighted

