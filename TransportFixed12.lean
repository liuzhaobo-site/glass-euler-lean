import MeshRate12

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


/-- Constants for the unsimplified reverse transport estimates used in the product
fixed point. No norm of a weak error is required as input. -/
theorem transport_fixed {C : ℝ} (hg : 1 < γ) (hh : 0 < H) (hc : IsCutProfile H₀)
    (hC : 0 < C) :
    ∃ ρ δ L B K a : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 < L ∧ 0 < B ∧ 0 < K ∧ 0 < a ∧
      ∀ V ∈ Ioc (0:ℝ) δ,
      ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {N k n d : ℕ}
        {F : MeshRun (Fin d) κ ν k n H} {r : Fin (10*k) ≃ ν}
        {S : Finset κ} {y : ν → ℝ} {J : Finset (Fin d)} {M : Schedule H k S J}
        {φ : ℝ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {W : Fin (10*k) → ℝ}
        {b σ h c G : ℝ} {E : Fin d → κ → ℝ},
      σ*b^3 ≤ 1 → Fixed γ V F H₀ φ r S y J M E →
      F.Observables γ → bandsMass F.a F.d F.k H ≤ ρ →
      (∀ s ∈ Ico 0 H, ∀ l, F.v s (la l) ∈ Icc (1/2:ℝ) (3/2)) →
      (∀ s ∈ Ico 0 H, ∀ i, F.v s (ld i) ∈ Icc (-3/2:ℝ) (-1/2)) →
      AssignedGrid γ F H₀ φ r y N z P W b σ C K a h c G →
      TransportTrial γ H V L (B*V) (reverseError (meshWidth 0 k) N 0) (reference γ) F.U := by
  obtain ⟨ε,c₀,T,cal⟩ := calibration hg
    (show 0 < stateMatrix γ (reference γ) 0 0 from Real.exp_pos _)
  obtain ⟨η,hη,hu⟩ := uniform_columns hg (show reference γ 1 = 0 from rfl) hh.le
  let W := min η (ε/2)
  have hε := cal.2.1
  have hW : 0 < W := by unfold W; positivity
  have hT := cal.2.2.2.1
  obtain ⟨δ₀,L,B,K,a,_,hδ₀,hL,hB,hK,ha,_,htr⟩ := Signed.transport_of_grid hT
    (windowCoeff_pos γ hT) (by have := contactCoeff_pos hg hT; positivity : 0 < 16*contactCoeff γ T)
    hg hh.le hc hC
  obtain ⟨δ₁,hδ₁,hg₁⟩ := geometry_range hT hg hh.le hc
  obtain ⟨δ₂,hδ₂,hs⟩ := spend_threshold γ hT
  refine ⟨2*W,min (min η δ₂) (min (1/24) (min δ₁ δ₀)),L,B,K,a,by positivity,by positivity,
    hL,hB,hK,ha,?_⟩
  intro V hV κ ν _ _ N k n d F r S y J M φ z P W' b σ h c G E hscale u ho hb hv hi e
  have hw : UniformColumns γ H W (reference γ) := hu W ⟨hW.le,min_le_left _ _⟩
  have hd : 2*W ≤ ε := by linarith [show W ≤ ε/2 from min_le_right _ _]
  have U := ((u.update hg hh.le hc cal ho hW hw hd hb hv hi).table hc hh.le).sites hc e.centers
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hV.2
  obtain ⟨hη',hs'⟩ := le_min_iff.mp h₁
  obtain ⟨hv',h₃⟩ := le_min_iff.mp h₂
  obtain ⟨hg',ht'⟩ := le_min_iff.mp h₃
  have hf := U.finite hg hc hh.le hT ⟨hV.1,hv'⟩
    (hs V ⟨hV.1,hs'⟩) (hu V ⟨hV.1.le,hη'⟩)
  have hgeo := hg₁ V ⟨hV.1,hg'⟩ hf
    ⟨U.signs,U.starts,U.horizon,U.principal,U.waves,M.d.time,U.launched⟩
  exact (htr V ⟨hV.1,ht'⟩ hscale hf e hgeo).1


end RateMap
end Glass.Reverse12.Weighted

