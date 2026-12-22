import RefineMass12
import BackFixed12
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted.RateMap
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {H₀ : ℝ → ℝ}

set_option maxHeartbeats 500000 in
/-- A mass budget for actual stationary labels at the common fixed
point. The bound depends only on the equation, not on the cut threshold
or any mesh dimension. The backward compensators need no prescribed
mass at time zero. -/
theorem sextic_fixed (hg : 1 < γ) (hh : 0 < H) (hc : IsCutProfile H₀) :
    ∃ ε R : ℝ, 0 < ε ∧ 0 < R ∧
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {k n d : ℕ}
      {F : MeshRun (Fin d) κ ν k n H} {r : Fin (10*k) ≃ ν}
      {S : Finset κ} {y : ν → ℝ} {J : Finset (Fin d)} {M : Schedule H k S J}
      {φ : ℝ → ℝ} {b σ : ℝ} {D : Fin d → κ → ℝ},
    0 < b → b ≤ ε → σ ≤ 1 → Fixed γ (4*b) F H₀ φ r S y J M D →
    F.Observables γ → bandsMass F.a F.d F.k H ≤ 8*b →
    (∀ s ∈ Ico 0 H, ∀ l, F.v s (la l) ∈ Icc (1/2:ℝ) (3/2)) →
    (∀ s ∈ Ico 0 H, ∀ i, F.v s (ld i) ∈ Icc (-3/2:ℝ) (-1/2)) →
    (∀ i, y (r i) = meshCenter k i) →
    (∑ l ∈ Jᶜ, F.a.m l 0) ≤ 2*4^8*(σ*b^3) →
    (∑ i, F.k.m (r i) H) ≤ R*b^6 := by
  have hp : 0 < stateMatrix γ (reference γ) 0 0 := Real.exp_pos _
  obtain ⟨δ,c₀,T,cal⟩ := calibration hg hp
  obtain ⟨η,hη,hu⟩ := uniform_columns hg (show reference γ 1 = 0 from rfl) hh.le
  let W := min η (δ/2)
  have hδ := cal.2.1
  have hW : 0 < W := by unfold W; positivity
  have hT := cal.2.2.2.1
  have hC := contactCoeff_pos hg hT
  let Q := spendCoeff (stateMatrix γ (reference γ) 0 0) T
  have hQ : 0 < Q := by unfold Q spendCoeff; positivity
  refine ⟨min (W/4) (min (1/96) (min (1/(192*Q)) (1/(2304*T)))),
    8*contactCoeff γ T*4^3*4*4^8,by positivity,by positivity,?_⟩
  intro κ ν _ _ k n d F r S y J M φ b σ D hb₀ hb hσ f ho hbnd hv hi hcenters hseed
  simp only [le_min_iff] at hb
  have hs : 24*Q*(4*b) ≤ 1/2 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 192*Q)).mp hb.2.2.1]
  have hs' : 288*T*(4*b) ≤ 1/2 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2304*T)).mp hb.2.2.2]
  have hw : UniformColumns γ H W (reference γ) := hu W ⟨hW.le,min_le_left _ _⟩
  have hd : 2*W ≤ δ := by linarith [show W ≤ δ/2 from min_le_right _ _]
  have ht := (f.update hg hh.le hc cal ho hW hw hd
    (hbnd.trans (by linarith only [hb.1])) hv hi).table hc hh.le
  have hsite := ht.sites hc hcenters
  have hvc : UniformColumns γ H (4*b) (reference γ) := hu (4*b) ⟨by positivity,(show 4*b ≤ W by linarith only [hb.1]).trans (min_le_left _ _)⟩
  have hf := hsite.finite hg hc hh.le hT ⟨by positivity,by linarith only [hb.2.1]⟩
    (hs.trans_lt (by norm_num)) hvc
  have h₀ := contact_sextic hf hsite.launched hg hc hh.le hT
    ⟨by positivity,by linarith only [hb.2.1]⟩ hs hs' hvc
    (J := J) (fun l hl => ht.backwards l hl 0 (left_mem_Icc.mpr hh.le)) hseed rfl
  exact h₀.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hσ)
    (by positivity))

end Glass.Reverse12.Weighted.RateMap
