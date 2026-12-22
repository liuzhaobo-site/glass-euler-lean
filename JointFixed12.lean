import TransportFixed12
import GateMiddle12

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



/-- The reverse conclusion in JointData, with e = 0 and V = 4b.
The transport constants and seed threshold are independent of all three
refinement indices. Only the terminal contact budget and finite matching
data are still required alongside the fixed mesh equations. -/
theorem joint_fixed {C : ℝ} (hg : 1 < γ) (hh : 0 < H) (hc : IsCutProfile H₀)
    (hC : 0 < C) :
    ∃ ε L B K a : ℝ, 0 < ε ∧ 0 < L ∧ 0 < B ∧ 0 < K ∧ 0 < a ∧
    ∀ {κ ν E : Type} [Fintype κ] [Fintype ν] [NormedAddCommGroup E] {N k n d m p : ℕ}
      {F : MeshRun (Fin d) κ ν k n H} {r : Fin (10*k) ≃ ν}
      {S : Finset κ} {y : ν → ℝ} {J : Finset (Fin d)} {M : Schedule H k S J}
      {φ : ℝ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {W : Fin (10*k) → ℝ}
      {b σ h c₀ c G R : ℝ} {D : Fin d → κ → ℝ} {u : Fin (m+1) → E},
    0 < m → 0 < p → ∀ hsize : k = (m+1)*p,
    b ≤ ε → σ ≤ 1 → Fixed γ (4*b) F H₀ φ r S y J M D →
    F.Observables γ → bandsMass F.a F.d F.k H ≤ 8*b →
    (∀ s ∈ Ico 0 H, ∀ l, F.v s (la l) ∈ Icc (1/2:ℝ) (3/2)) →
    (∀ s ∈ Ico 0 H, ∀ i, F.v s (ld i) ∈ Icc (-3/2:ℝ) (-1/2)) →
    AssignedGrid γ F H₀ φ r y N z P W b σ C K a h c₀ G →
    (∀ l ∉ J, Middle H (F.a.X l)) → (∀ i ∈ S, Middle H (F.d.X i)) →
    (1+C)*σ*(amountCoeff γ h c₀ G)⁻¹ ≤ 1 →
    (∀ i : Fin (10*(m+1)*p), meshWeights p c b (meanJumps u) i ≤ W
      (i.cast (by rw [hsize,Nat.mul_assoc]))) →
    (∑ i, F.k.m (r i) H) ≤ R*b^6 →
    SliceEq 1 (F.U 0) (const (reference γ)) ∧
    TransportTrial γ H (4*b) L (B*(4*b)) (reverseError (meshWidth 0 k) N 0)
      (reference γ) F.U ∧ StationaryTrace γ (F.U H) ∧
    ∃ Z : ℝ → ℝ, midSamples m (entropy γ ∘ F.U H) = midSamples m Z ∧
      Differentiable ℝ Z ∧ Antitone Z ∧ eVariationOn Z univ ≤ ENNReal.ofReal (R*b^6) ∧
      ∀ i : Fin (10*(m+1)*p), ∀ x ∈ meshCell m p i.val, x ∈ Ioo (0:ℝ) 1 →
        meshWeights p c b (meanJumps u) i / meshWidth m p ≤ -deriv Z x := by
  obtain ⟨ρ,δ,L,B,K,a,hρ,hδ,hL,hB,hK,ha,htr⟩ := transport_fixed hg hh hc hC
  obtain ⟨ε,c₁,T,cal⟩ := calibration hg
    (show 0 < stateMatrix γ (reference γ) 0 0 from Real.exp_pos _)
  obtain ⟨η,hη,hu⟩ := uniform_columns hg (show reference γ 1 = 0 from rfl) hh.le
  let W := min η (ε/2)
  have hε := cal.2.1
  have hW : 0 < W := by unfold W; positivity
  refine ⟨min (min (ρ/8) (δ/4)) (min (W/4) 1),L,B,K,a,by positivity,hL,hB,hK,ha,?_⟩
  intro κ ν E _ _ _ N k n d m p F r S y J M φ z P W' b σ h c₀ c G R D u
    hm hp hsize hb hσ f ho hbnd hv hi e hta htd hsmall hbase hcontact
  simp only [le_min_iff] at hb
  have hb₀ := e.budget.strength
  have hv₀ : 4*b ∈ Ioc (0:ℝ) δ := ⟨by positivity,by linarith [hb.1.2]⟩
  have hs : σ*b^3 ≤ 1 := (mul_le_of_le_one_left (by positivity) hσ).trans
    (pow_le_one₀ hb₀.le hb.2.2)
  have htr' := htr (4*b) hv₀ hs f ho
    (hbnd.trans (by linarith only [hb.1.1])) hv hi e
  have hw : UniformColumns γ H W (reference γ) := hu W ⟨hW.le,min_le_left _ _⟩
  have hd : 2*W ≤ ε := by linarith [show W ≤ ε/2 from min_le_right _ _]
  have hu' := (f.update hg hh.le hc cal ho hW hw hd
    (hbnd.trans (by linarith only [hb.2.1])) hv hi).table hc hh.le
  have hk : 2 ≤ k := by rw [hsize]; nlinarith
  obtain ⟨_,_,row⟩ := e.cell ⟨0,by omega⟩
  obtain ⟨h₀,h₁⟩ := middle_clear (by linarith only [row.horizon]) hc hu' hta htd
  obtain ⟨hinit,hstat,hend⟩ := f.traces e hg hh.le hm hk hsize h₀ h₁ hsmall hbase hcontact
  exact ⟨hinit,htr',hstat,hend⟩



end RateMap
end Glass.Reverse12.Weighted

