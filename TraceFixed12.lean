import MeshRate12
import ContactMatch12
import Sampling12
import Paper.Sections.InitialState
import Paper.Sections.TerminalState

noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ} {p : State}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap


variable {a b δ : ℝ}



variable {C K σ c₀ c G R : ℝ} {n' : ℕ} {m p₀ : ℕ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ}
    {W : Fin (10*N) → ℝ} {flags : Fin L → κ → ℝ}
    {E : Type} [NormedAddCommGroup E] {u : Fin (m+1) → E}

/-- Both acoustic populations have left the open physical interval, and
their initial supports were exterior. Only zero density is needed. -/
def Exterior (F : MeshRun (Fin L) κ ν N n H) (s : ℝ) : Prop :=
  (∀ x ∈ Ioo (0:ℝ) 1, ∀ l, F.a.labelDensity s x l = 0) ∧
  ∀ x ∈ Ioo (0:ℝ) 1, ∀ i, F.d.labelDensity s x i = 0

theorem Fixed.traces (f : Fixed γ V F H₀ φ r S y J M flags)
    (g : AssignedGrid γ F H₀ φ r y n' z P W b σ C K a h c₀ G)
    (hg : 1 < γ) (hh : 0 ≤ H) (hm : 0 < m) (hf : 2 ≤ N) (hsize : N = (m+1)*p₀)
    (h0 : Exterior F 0) (hH : Exterior F H)
    (hsmall : (1+C)*σ*(amountCoeff γ h c₀ G)⁻¹ ≤ 1)
    (hbase : ∀ i : Fin (10*(m+1)*p₀),
      meshWeights p₀ c b (meanJumps u) i ≤ W (i.cast (by rw [hsize,Nat.mul_assoc])))
    (hcontact : (∑ i, F.k.m (r i) H) ≤ R*b^6) :
    SliceEq 1 (F.U 0) (const (reference γ)) ∧ StationaryTrace γ (F.U H) ∧
    ∃ Z : ℝ → ℝ, midSamples m (entropy γ ∘ F.U H) = midSamples m Z ∧
      Differentiable ℝ Z ∧ Antitone Z ∧ eVariationOn Z univ ≤ ENNReal.ofReal (R*b^6) ∧
      ∀ i : Fin (10*(m+1)*p₀), ∀ x ∈ meshCell m p₀ i.val, x ∈ Ioo (0:ℝ) 1 →
        meshWeights p₀ c b (meanJumps u) i / meshWidth m p₀ ≤ -deriv Z x := by
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  have hi := f.motion.initial_physical hg hp hh h0.1 h0.2 (fun i => (f.plan.stationary i).1)
  have ht : H ∈ Icc (0:ℝ) H := right_mem_Icc.mpr hh
  let mass := fun i : Fin (10*N) => F.k.m (r i) H
  let Q := meshStationary N φ mass
  have he (x : ℝ) : bandDensity F.k.X F.k.m F.k.φ H x = Q x := by
    unfold bandDensity Q meshStationary
    rw [← Equiv.sum_comp r (fun i => F.k.m i H * F.k.φ i (x-F.k.X i H))]
    exact Finset.sum_congr rfl fun i _ => by
      rw [(f.plan.stationary _).2.1,(f.plan.stationary _).2.2 _ ht,g.centers]
  have hn (i) : 0 ≤ mass i := F.k.pos _ _ ht
  obtain ⟨hc,hq,hs,_,hint⟩ := meshStationary_spec (m := mass) f.plan.kernel hf hn
  let s := entropy γ (F.U H (1/2)) + ∫ t in (0:ℝ)..1/2, Q t
  have hval : entropy γ (F.U H (1/2)) = entropyPrimitive s Q (1/2) := by
    simp [entropyPrimitive,s]
  obtain ⟨hd,ha,_,_,hq',hv⟩ := entropy_primitive s hc hq (subset_closure.trans hs)
    (hint.trans_le hcontact)
  have hder := f.motion.terminal_state hh hH.1 hH.2
  simp only [he] at hder
  obtain ⟨q,v,hU⟩ := stationary_slice_anchor (U := F.U H) (Q := Q) hg (fun x _ => f.motion.physical H ht x)
    (fun _ _ => rfl) hder (by norm_num : (1/2:ℝ) ∈ Ioo 0 1)
    hval (fun x _ => entropyPrimitive_deriv s hc.continuous x)
  have hg₀ : SliceEq 1 (F.U H) (fun x => gasState γ q v (entropyPrimitive s Q x)) := by
    unfold SliceEq dx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hU x hx
  have hg₁ := gas_samples hg hm hg₀
  refine ⟨?_,hg₁.1,_,hg₁.2,hd.differentiable (by simp),ha,hv,?_⟩
  · unfold SliceEq dx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hi x hx
  intro i x hx _
  have hδ : meshWidth 0 N = meshWidth m p₀ := by
    rw [hsize]
    unfold meshWidth
    push_cast
    ring
  have hx' : x ∈ meshCell 0 N i.val := by simpa only [meshCell,meshEdge,hδ] using hx
  let j : Fin (10*N) := i.cast (by rw [hsize,Nat.mul_assoc])
  obtain ⟨_,_,e⟩ := g.cell j
  rw [hq',← hδ]
  exact e.terminal_sum (meshCenter N) mass j rfl rfl hn ((meshCenter_half N j).mp hx')
    (g.nonneg j) (hbase i) g.budget.strength g.budget.scale g.budget.total
    g.budget.weightCoeff g.budget.budget hsmall



end RateMap
end Glass.Reverse12.Weighted

