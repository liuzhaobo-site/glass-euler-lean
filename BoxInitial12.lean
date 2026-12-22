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

namespace Moved
variable (g : Moved γ ρ d b H₀ φ M hH hN flags initial o p move u A₀)
    (hφ : IsLeafKernel φ) (q : ℝ → ℝ → CrossingBook (Fin L) κ (Tags N))


theorem at_zero (hv : move v = p v) (hi : ∀ e, 0 ≤ initial e v)
    (e : Slots L κ N) (hf : backward (labels J (order u v)) e = false) :
    trialMass (g.run hφ q v) e 0 = initial (swapLabel κ (Tags N) (order u v) e) v := by
  have h := g.rates hφ q hv e 0 (left_mem_Icc.mpr hH.le)
  dsimp only at h
  rw [h,hf]
  simp [clipped, max_eq_left (hi _)]

theorem actual_rate (hv : move v = p v) (hi : ∀ e, 0 ≤ initial e v)
    (e : Slots L κ N) (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
    let σ := order u v
    let F := g.run hφ q v
    trialMass F e t = clipped H (backward (labels J σ) e)
      (fun _ : Unit => trialMass F e 0)
      (fun _ z => (meshData γ F H₀ (Equiv.refl _) (ranked M σ)
        hN (flags ∘ σ) z).book.jointRate e) () t := by
  dsimp only
  have h := g.rates hφ q hv e t ht
  dsimp only at h
  rw [h]
  cases he : backward (labels J (order u v)) e with
  | true => rfl
  | false => rw [g.at_zero hφ q hv hi e he]

theorem contact_zero (hv : move v = p v) (hi : ∀ e, 0 ≤ initial e v)
    (hk : ∀ k, initial (lk k) v = 0) (k : Tags N) :
    (g.run hφ q v).k.m k 0 = 0 :=
  (g.at_zero hφ q hv hi (lk k) rfl).trans (hk k)

end Moved

open Layout
variable {A : Fin L ≃ (Fin n × Tags N) ⊕ LaunchSlot H N}
    {D₀ : κ ≃ Fin n ⊕ LaunchSlot H N} {σ : ℝ} {z : ℕ → ℝ} {W : X → Tags N → ℝ}

namespace Moved
variable (g : Moved γ ρ d b H₀ φ (plan A D₀) hH hN (designated A D₀)
    (fun e v => Seeds.initial A D₀ b σ z (W v) e) o p move u A₀)
    (hφ : IsLeafKernel φ) (q : ℝ → ℝ → CrossingBook (Fin L) κ (Tags N))
    (hv : move v = p v) (hi : ∀ e, 0 ≤ Seeds.initial A D₀ b σ z (W v) e)
include hv hi

theorem target_zero (j : Fin n × Tags N) :
    (g.run hφ q v).a.m ((order u v).symm (A.symm (.inl j))) 0 =
      targetMass b σ (∑ i, W v i) (W v j.2) (meshCenter N j.2) z (j.1.val+1) := by
  let l := (order u v).symm (A.symm (.inl j))
  have hf : backward (labels (second A) (order u v)) (la (κ := κ) (ν := Tags N) l) = false := by
    change decide (l ∈ labels (second A) (order u v)) = false
    simp [labels,second_iff,l]
  refine (g.at_zero hφ q hv hi (la l) hf).trans ?_
  change Seeds.left A b σ z (W v) (order u v l) = _
  simp [Seeds.left,l]

theorem principal_zero (j : Fin n) :
    (g.run hφ q v).d.m (D₀.symm (.inl j)) 0 = b/((j.val:ℝ)+1)^2 := by
  refine (g.at_zero hφ q hv hi (ld (D₀.symm (.inl j))) rfl).trans ?_
  change Seeds.right D₀ b (D₀.symm (.inl j)) = _
  simp [Seeds.right]

theorem ordinary_zero {i : κ} (h : i ∉ first D₀) :
    (g.run hφ q v).d.m i 0 = 0 := by
  refine (g.at_zero hφ q hv hi (ld i) rfl).trans ?_
  change Seeds.right D₀ b i = _
  simp [Seeds.right,place A D₀ h]

theorem target_total (hW : ∀ i, 0 ≤ W v i) (hb : 0 < b) (hs : 0 < σ)
    (hz : Glass.Reverse12.Schedule z) :
    ∑ l ∈ (labels (second A) (order u v))ᶜ, (g.run hφ q v).a.m l 0 ≤ 2 * 4^8 * (σ*b^3) := by
  have h := Seeds.left_budget A hW hb hs hz hN
  rw [← Equiv.sum_comp (order u v) (Seeds.left A b σ z (W v))] at h
  refine le_trans ?_ h
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (labels (second A) (order u v))ᶜ) ?_)
  · refine Finset.sum_le_sum fun l hl => le_of_eq ?_
    exact g.at_zero hφ q hv hi (la l) (decide_eq_false (Finset.mem_compl.mp hl))
  intro l _ _
  exact hi (la (order u v l))

end Moved




end RateMap
end Glass.Reverse12.Weighted

