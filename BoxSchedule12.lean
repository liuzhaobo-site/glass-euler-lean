import StartBox12
import CoverGeometry12
import Separation12
import MovedRun12
import BoxLayout12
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
open Real
variable {A : Fin L ≃ (Fin n × Tags N) ⊕ LaunchSlot H N}
    {D₀ : κ ≃ Fin n ⊕ LaunchSlot H N} {σ : ℝ} {z : ℕ → ℝ} {W : X → Tags N → ℝ}
    {times : Fin n × Tags N → X → ℝ}

theorem narrow (hN : 0 < N) (hf : meshWidth 0 N ≤ launchResolution n) :
    meshWidth 0 N ≤ 1/16 ∧ (n:ℝ) * meshWidth 0 N ≤ 1 := by
  let w := meshWidth 0 N
  have hw : 0 < w := mesh_width_pos _ hN
  have hm : √w * (20*((n:ℝ)+1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (sqrt_le_iff.mpr ⟨by positivity,hf⟩)
  have hu : √w ≤ 1/20 := by linarith [show 0 ≤ √w*n by positivity]
  have hw' : w ≤ √w := by
    simpa [Real.mul_self_sqrt hw.le] using
      mul_le_mul_of_nonneg_right (hu.trans (by norm_num : (1:ℝ)/20 ≤ 1)) (sqrt_nonneg w)
  change w ≤ _ ∧ (n:ℝ)*w ≤ _
  refine ⟨by linarith, (mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ (n:ℝ))).trans ?_⟩
  linarith [sqrt_nonneg w]

theorem principal_gap_box (hz : Glass.Reverse12.Schedule z) (hN : 0 < N)
    (hf : meshWidth 0 N ≤ launchResolution n) {j k : Fin n} (he : j ≠ k) :
    meshWidth 0 N < |H/2 + 32*z (j.val+1) - (H/2 + 32*z (k.val+1))| := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw : meshWidth 0 N ≤ 1/(n:ℝ) :=
    (le_div_iff₀' hn).mpr (narrow hN hf).2
  have hd : 1/(n:ℝ) ≤ |z (j.val+1) - z (k.val+1)| := by
    rcases he.lt_or_gt with hi|hi
    · rw [abs_sub_comm]
      exact hz.distant (by omega) (by omega) (by omega)
    exact hz.distant (by omega) (by omega) (by omega)
  rw [show H/2 + 32*z (j.val+1) - (H/2 + 32*z (k.val+1)) =
    32 * (z (j.val+1) - z (k.val+1)) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 32)]
  linarith only [mesh_width_pos 0 hN,hw,hd]

theorem Start.paths
    (ho : ∀ e v, o.place e v = assignedY A D₀ z e)
    (ht : o.time = assignedTime A D₀ times) (v : X) :
    let M := plan A D₀
    (∀ j : LaunchSlot H N, o.time (la (M.a j)) v = launchTime j.1 ∧
      o.place (la (M.a j)) v = launchCenter N j.2) ∧
    (∀ i, o.time (ld i) v = M.d.time i) ∧
    (∀ i ∉ first D₀, o.place (ld i) v = M.d.center i) := by
  intro M
  refine ⟨fun j => ?_,fun i => ?_,fun i hi => ?_⟩
  · have h : A (M.a j) = Sum.inr j := A.apply_symm_apply _
    simp [ho,ht,assignedTime,assignedY,la,h]
  · by_cases hi : i ∈ first D₀
    · obtain ⟨j,hj⟩ := (first_iff D₀ i).mp hi
      simp [ht,assignedTime,ld,hj,LaunchTable.time,hi]
    simp [ht,assignedTime,ld,Layout.place A D₀ hi,LaunchTable.time,hi,M]
  simp [ho,assignedY,ld,Layout.place A D₀ hi,LaunchTable.center,hi,M]

namespace Moved
variable (g : Moved γ ρ d b H₀ φ (plan A D₀) hH hN flags initial o p move u A₀)
    (hφ : IsLeafKernel φ) (q : ℝ → ℝ → CrossingBook (Fin L) κ (Tags N))
    (hv : move v = p v) (ho : ∀ e v, o.place e v = assignedY A D₀ z e)
    (ht : o.time = assignedTime A D₀ times)
include hv ho ht

theorem principal_position (j : Fin n) :
    (g.run hφ q v).d.X (D₀.symm (.inl j)) 0 = H/2+32*z (j.val+1) := by
  have h := (g.coord hv _ (left_mem_Icc.mpr hH.le)).2.1 (D₀.symm (.inl j))
  simp [nextPath,ho,ht,assignedTime,assignedY,ld] at h
  exact h

theorem start_gap (hz : Glass.Reverse12.Schedule z) (hf : meshWidth 0 N ≤ launchResolution n) :
    let F := g.run hφ q v
    ∀ i ∈ first D₀, ∀ j ∈ first D₀, i ≠ j → meshWidth 0 N < |F.d.X i 0-F.d.X j 0| := by
  intro F i hi j hj he
  obtain ⟨l,hl⟩ := (first_iff D₀ i).mp hi
  obtain ⟨k,hk⟩ := (first_iff D₀ j).mp hj
  have hn : l ≠ k := fun e => he (D₀.injective (hl.trans ((congrArg (@Sum.inl (Fin n) (LaunchSlot H N)) e).trans hk.symm)))
  rw [← D₀.symm_apply_eq.mpr hl.symm,← D₀.symm_apply_eq.mpr hk.symm]
  rw [g.principal_position hφ q hv ho ht,g.principal_position hφ q hv ho ht]
  exact principal_gap_box hz hN hf hn


omit hv ho ht in
theorem principal_secants (i : κ) (s : ℝ) (hs : s ∈ Icc (0:ℝ) H) :
    let F := g.run hφ q v
    F.d.X i 0 - F.d.X i s ∈ Icc (3/4*s) (5/4*s) := by
  intro F
  have h₀ := left_mem_Icc.mpr hH.le
  have hh := (((p v).property.1.2 i (mem_univ _)).2 ⟨0,h₀⟩ ⟨s,hs⟩ hs.1)
  have h (t : ℝ) : F.d.X i t = (readBox hH.le p v t).1.2 i := (g.readout hφ q t).2.2.1 i
  rw [h,h]
  simp only [readBox,slab,projIcc_of_mem hH.le h₀,projIcc_of_mem hH.le hs]
  simp only at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem assigned_central (hh : 2048 ≤ H) (hz : Glass.Reverse12.Schedule z)
    (he : ∀ j, times j v ∈ Icc (0:ℝ) H ∧
        (u v (times j v)).1.1 (A.symm (.inl j)) = meshCenter N j.2 ∧
        (u v (times j v)).1.2 (D₀.symm (.inl j.1)) = meshCenter N j.2) :
    let F := g.run hφ q v
    (∀ l ∉ labels (second A) (order u v), Central H (F.a.X l)) ∧
    (∀ i ∈ first D₀, Central H (F.d.X i)) := by
  intro F
  have h (j : Fin n × Tags N) : times j v ∈ Icc (H/4+16) (3*H/4-16) :=
    hit_central (X := F.d.X (D₀.symm (.inl j.1))) (z := z (j.1.val+1)) hh
      ⟨hz.range_lower _ (by omega),hz.range_bound _ (by omega)⟩
      (meshCenter_mem hN j.2) (g.principal_position hφ q hv ho ht j.1)
      (fun s hs => g.principal_secants hφ q _ s hs) (he j).1 (he j).2.2
  constructor
  · intro l hl
    cases ha : A (order u v l) with
    | inl j =>
      refine ⟨times j v,h j,?_⟩
      have hh' := (he j).2.1
      rw [A.symm_apply_eq.mpr ha.symm] at hh'
      change (u v (times j v)).1.1 (order u v l) ∈ _
      rw [hh']
      exact meshCenter_mem hN _
    | inr j =>
      exact False.elim (hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(second_iff _ _).mpr ⟨j,ha⟩⟩))
  intro i hi
  obtain ⟨k,hk⟩ := (first_iff D₀ i).mp hi
  let j : Fin n × Tags N := (k,⟨0,by omega⟩)
  refine ⟨times j v,h j,?_⟩
  rw [← D₀.symm_apply_eq.mpr hk.symm]
  change (u v (times j v)).1.2 (D₀.symm (.inl j.1)) ∈ _
  rw [(he j).2.2]
  exact meshCenter_mem hN j.2

end Moved



end RateMap
end Glass.Reverse12.Weighted

