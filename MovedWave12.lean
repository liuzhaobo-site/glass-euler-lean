import MovedPath12
import FreeGap12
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



theorem shared (hc : IsCutProfile H₀)
    (hf : L * (meshWidth 0 N)^3 ≤ 1/16)
    (hflo : ∀ᵐ t ∂dx H, CenterFlow (g.run hφ q v) t) :
    SharedSpeed (g.run hφ q v).a H₀ (meshWidth 0 N) := by
  refine ⟨Tuple.monotone_sort (initialCenters u v),hf,?_⟩
  intro l j
  unfold dx at hflo
  rw [restrict_Ioo_eq_restrict_Icc] at hflo
  filter_upwards [hflo] with t ht hp
  rw [(ht.1 j).deriv,(ht.1 l).deriv]
  exact (leftVelocity_eq_of_pattern (l := l) (i := j) γ φ hc (mesh_width_pos 0 hN)
    (initialCenters u v ∘ order u v) (meshCenter N) S t (branch u (order u v) v t) hp).symm

theorem guarded (hc : IsCutProfile H₀)
    (hsh : SharedSpeed (g.run hφ q v).a H₀ (meshWidth 0 N)) :
    GuardedMotion γ (g.run hφ q v) H₀ := by
  let F := g.run hφ q v
  let w := meshWidth 0 N
  let Z := initialCenters u v ∘ order u v
  have hw : 0 < w := mesh_width_pos 0 hN
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht hgap l i
  let P := pattern H₀ w Z t
  let m := branch u (order u v) v t
  have hq : sliceQ φ w (meshCenter N) m = bandsQ F.a F.d F.k t := by
    funext e
    rcases e with (l|i)|k <;> rfl
  have hp : prior w P m.1.1 l = precedingWaves F.a H₀ w t l :=
    prior_eq_preceding hgap hc hw hsh ht l
  have hm : blockMass P (fun j => m.2.1 (la j)) l = waveMass F.a H₀ w t l := by
    unfold blockMass waveMass activeMass
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : P l j
    · rw [ite_eq_left hj,ite_eq_left (show 0 < groupWeight H₀ w (fun r => F.a.X r 0) t l j from hj)]
      rfl
    rw [ite_eq_right hj,ite_eq_right (show ¬0 < groupWeight H₀ w (fun r => F.a.X r 0) t l j from hj)]
  have he : F.v t (la i) = leftVelocity γ H₀ φ w Z (meshCenter N) S P t m l :=
    (leftVelocity_eq_of_pattern (l := l) (i := i.val) γ φ hc hw Z (meshCenter N) S t m i.property).symm
  change F.v t (la i) = waveReference γ F H₀ t l *
    Real.exp (-speedCorrection γ (bandsQ F.a F.d F.k t) (F.R t)
      (precedingWaves F.a H₀ w t l))
  rw [he]
  unfold leftVelocity priorCost sliceSpeed waveReference
  rw [hm,hp,hq,acousticVelocity_eq,one_mul,one_mul]
  rfl

theorem waves (hc : IsCutProfile H₀) (hg : 1 < γ) (hr : SpeedRange γ ρ d C K D)
    (hv : move v = p v) (hb : b ≤ 1/48)
    (hshape : let F := g.run hφ q v; Shapes F.a F.d F.k (meshCenter N) φ (meshWidth 0 N))
    (he : ↥(Jᶜ) ≃ S × Tags N)
    (hf : meshWidth 0 N ≤ routeResolution H (Fintype.card S))
    (hflo : ∀ᵐ t ∂dx H, CenterFlow (g.run hφ q v) t) :
    WaveMotion γ (g.run hφ q v) H₀ := by
  obtain ⟨hT,_,hcount⟩ := M.bounds he hH.le hN hf
  have hsh := g.shared hφ q hc hcount hflo
  exact (free_split hg hH.le hc (g.motion (v := v) hφ q hr hg hc)
    (fun l => (hshape.left l).1) (g.budget hφ q hv H (right_mem_Icc.mpr hH.le))
    hb hshape.small hT hφ (fun l => (hshape.left l).2) hsh (g.guarded hφ q hc hsh) hflo).1

end Moved



end RateMap
end Glass.Reverse12.Weighted

