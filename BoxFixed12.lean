import MovedWave12
import BoxSchedule12
import BoxInitial12
import CoverRows12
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

variable {p move : X → ↥(box L κ (Tags N) H (8*b) R)}
    {o : Start L κ N X H} {initial : Slots L κ N → X → ℝ}
    {M : Schedule H N S J} {hH : 0 < H} {hN : 0 < N} {flags : Fin L → κ → ℝ}
    {v : X}


open Layout
variable {A : Fin L ≃ (Fin n × Tags N) ⊕ LaunchSlot H N}
    {D₀ : κ ≃ Fin n ⊕ LaunchSlot H N} {σ E : ℝ} {z : ℕ → ℝ} {W : X → Tags N → ℝ}
    {times : Fin n × Tags N → X → ℝ}

namespace Moved
variable (g : Moved γ ρ d b H₀ φ (plan A D₀) hH hN (designated A D₀)
    (fun e v => Seeds.initial A D₀ b σ z (W v) e) o p move u A₀)
    (hφ : IsLeafKernel φ) (q : ℝ → ℝ → CrossingBook (Fin L) κ (Tags N))
    (hv : move v = p v) (hi : ∀ e, 0 ≤ Seeds.initial A D₀ b σ z (W v) e)
    (ho : ∀ e v, o.place e v = assignedY A D₀ z e)
    (ht : o.time = assignedTime A D₀ times)
    (hh : 2048 ≤ H) (hz : Glass.Reverse12.Schedule z)
    (he : ∀ j, times j v ∈ Icc (0:ℝ) H ∧
        (u v (times j v)).1.1 (A.symm (.inl j)) = meshCenter N j.2 ∧
        (u v (times j v)).1.2 (D₀.symm (.inl j.1)) = meshCenter N j.2)
    (hr : Constants γ ρ d C K D V δ a E) (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hf : meshWidth 0 N ≤ routeResolution H n)
include hv hi ho ht hh hz he hr hg hc hf

theorem covered
    (hs : let F := g.run hφ q v; Shapes F.a F.d F.k (meshCenter N) φ (meshWidth 0 N))
    (hp : PathUpdates γ (g.run hφ q v) (ranked (plan A D₀) (order u v))) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, Covered (g.run hφ q v) t x := by
  let F := g.run hφ q v
  let π := order u v
  let J := labels (second A) π
  let f := designated A D₀ ∘ π
  have hd (l i) : f l i = 0 ∨ f l i = 1 := binary A D₀ _ _
  have hf' : meshWidth 0 N ≤ launchResolution (Fintype.card (first D₀)) := by
    rw [principals]
    exact (le_min_iff.mp hf).1
  have sl : ∀ s ∈ Ico 0 H, Slice γ V (baseH γ) δ F s := g.slice hφ q hr hg hc
  obtain ⟨ha,hb⟩ := g.assigned_central hφ q hv ho ht hh hz he
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t hmem
  refine Eventually.of_forall fun x => coverage (hN := hN) (r := Equiv.refl _)
    hs hp hg hc hr.calibrated hd hf' sl ha hb ?_ ?_ hmem x
  · intro l hl s h
    have h₁ := g.rates hφ q hv (la l) s h
    have h₂ : backward J (la (κ := κ) (ν := Tags N) l) = true := by
      change decide (l ∈ J) = true
      exact decide_eq_true hl
    dsimp only at h₁
    rw [h₂] at h₁
    exact h₁
  intro i hi' s h
  have h₁ := g.actual_rate hφ q hv hi (ld i) s h
  have h₂ : trialMass F (ld i) 0 = 0 := g.ordinary_zero hφ q hv hi hi'
  dsimp only at h₁
  rw [h₂] at h₁
  exact h₁


/-- The representative can be registered for every input. At a fixed trial
all of its clauses, including coverage and the balance over the launch step,
hold for this same choice of representative. -/
theorem fixed [CompactSpace X] (hb : b ≤ 1/48)
    (hq : D * (K * (C*d + ρ) + d + d) ≤ 1/4)
    (hreg : ∀ z : ℝ × ℝ, ((g.run hφ q v).P z.1 z.2).rate =
      (meshData γ (g.run hφ q v) H₀ (Equiv.refl _) (ranked (plan A D₀) (order u v))
        hN (designated A D₀ ∘ order u v) z).book.jointRate) :
    let π := order u v
    Fixed γ (4*b) (g.run hφ q v) H₀ φ (Equiv.refl _) (first D₀) (meshCenter N)
      (labels (second A) π) (ranked (plan A D₀) π) (designated A D₀ ∘ π) := by
  intro π
  let F := g.run hφ q v
  have hf' : meshWidth 0 N ≤ routeResolution H (Fintype.card (first D₀)) := by
    rw [principals]
    exact hf
  have hn := (le_min_iff.mp hf).1
  obtain ⟨h₁,h₂,h₃⟩ := Start.paths ho ht v
  have hp := g.path hφ q hv h₁ h₂ h₃
  have hmot := g.motion (v := v) hφ q hr.toSpeedRange hg hc
  obtain ⟨hobs,hgen,hord,hleft,hright⟩ := g.facts (v := v) hφ q hr hg hc hq
  have hk : ∀ k, F.k.m k 0 = 0 := g.contact_zero hφ q hv hi (fun _ => rfl)
  have hs := g.shapes hφ q (narrow hN hn).1 hk hp hmot hobs hleft hright
  have he₀ : Nonempty (↥((second A)ᶜ) ≃ ↥(first D₀) × Tags N) := by
    have hm := targets A D₀ (Equiv.refl _)
    have hx : labels (second A) (Equiv.refl _) = second A := by ext l; simp [labels]
    rw [hx] at hm
    exact hm
  have hw := g.waves hφ q hc hg hr.toSpeedRange hv hb hs he₀.some
    hf' (hp.flow hH.le (mesh_width_pos 0 hN) hobs hmot)
  refine ⟨hmot,hs,hord,g.budget hφ q hv 0 (left_mem_Icc.mpr hH.le),hgen,
    (g.continuous hφ q hr.toSpeedRange hg hc).continuousOn,?_,
    g.start_gap hφ q hv ho ht hz hn,hp,hw,hf',hN,targets A D₀ π,
    fun i h => g.ordinary_zero hφ q hv hi h,g.ordinary hφ q,
    fun l i => binary A D₀ (π l) i,g.covered hφ q hv hi ho ht hh hz he hr hg hc hf hs hp,
    hreg,g.actual_rate hφ q hv hi⟩
  intro s _
  constructor
  · intro l
    linarith only [(abs_le.mp (hleft s l)).1]
  intro i
  linarith only [(abs_le.mp (hright s i)).2]

end Moved



end RateMap
end Glass.Reverse12.Weighted

