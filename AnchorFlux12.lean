import AnchorLip12

/-! The Lipschitz constant of the anchor flux is proportional to the instantaneous mass. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h : ℝ} {L N n : ℕ} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap
open LeafTable Metric
open scoped NNReal


variable {a b δ : ℝ}


variable {X : Type} [TopologicalSpace X]
    {G : X → MeshRun (Fin L) κ ν N n H} {ι : Type} {i : SpeedBand}
    {A : X → TrialBand ι i H}



variable {ρ d C K D : ℝ} {u : X → ℝ → SliceState L κ ν}
    {Y : ν → ℝ} {Z₀ : X → Fin L → ℝ}



theorem mix_change {ι : Type} [Fintype ι] (q : ι → ℝ → ℝ) (c c' : ι → ℝ)
    (R : ι → GasMatrix) (hm : ∀ i x, 0 ≤ q i x) (hi : ∀ i, Integrable (q i))
    {K B : ℝ} (hc : ∀ i, |c i - c' i| ≤ B) (hr : ∀ i, ‖R i‖ ≤ K) :
    (∫ x, ‖mixPhi (fun i => q i x) c R - mixPhi (fun i => q i x) c' R‖) ≤
      B*K * (∑ i, ∫ x, q i x) := by
  let D := fun i => (c i - c' i) • R i
  have he (x : ℝ) :
      mixPhi (fun i => q i x) c R - mixPhi (fun i => q i x) c' R =
        ∑ i, q i x • D i := by
    rw [mixPhi,mixPhi,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold D
    rw [smul_smul,← sub_smul,← sub_mul,mul_comm]
  simp_rw [he]
  have h : Integrable (fun x => ∑ i, q i x • D i) :=
    integrable_finsetSum _ fun i _ => (hi i).smul_const _
  calc
    _ ≤ ∫ x, ∑ i, B*K * q i x := by
      apply integral_mono h.norm (integrable_finsetSum _ fun i _ => (hi i).const_mul _)
      intro x
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul,Real.norm_of_nonneg (hm i x),mul_comm]
      apply mul_le_mul_of_nonneg_right _ (hm i x)
      rw [show D i = (c i - c' i) • R i from rfl,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hc i) (hr i) (norm_nonneg _) ((abs_nonneg _).trans (hc i))
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _),Finset.mul_sum]
      simp_rw [integral_const_mul]

def FluxConstant (γ ρ d F : ℝ) : Prop :=
  0 < F ∧ ∀ {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {H₀ φ : ℝ → ℝ} {w : ℝ}, IsCutProfile H₀ → IsLeafKernel φ → 0 < w →
    ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
    (a : ℝ) (P : CutPattern L) (t : ℝ) (v : SliceState L κ ν),
    positiveTotal v.2.1 ≤ d →
    ∀ A ∈ closedBall (stateMatrix γ (reference γ)) ρ,
    ∀ B ∈ closedBall (stateMatrix γ (reference γ)) ρ,
      ‖sliceFlux γ H₀ φ w Z Y S τ a P t (anchorAt v A) -
        sliceFlux γ H₀ φ w Z Y S τ a P t (anchorAt v B)‖ ≤
        F * positiveTotal v.2.1 * ‖A - B‖

theorem anchor_flux (hr : SpeedRange γ ρ d C K D) (hg : 1 < γ) :
    ∃ F, FluxConstant γ ρ d F := by
  obtain ⟨J,hJ,hb⟩ := label_bounds hg
  obtain ⟨E,hE,hΦ⟩ := slicePhi_bound hg
  let M := C * d + ρ + ‖stateMatrix γ (reference γ)‖
  have hM : 0 < M := by
    have hu := hr.bound
    have hv := hr.mass
    have hx := hr.radius
    unfold M
    positivity
  have hD := hr.lip_pos
  have hK := hr.pos
  refine ⟨2 * E + M * (2 * D * K * J),by positivity,?_⟩
  intro L κ ν _ _ H₀ φ w hc hφ hw Z Y S τ a P t v hv A ha B hB
  let F := fun A => slicePhi γ H₀ φ w Z Y S τ a P t (anchorAt v A)
  let U := fun A x => stateMatrix γ (sliceProfile γ H₀ φ w Z Y S t (anchorAt v A) x)
  obtain ⟨hF,hi,hf⟩ := hΦ hr hc hφ hw Z Y S τ a P t (anchorAt v A) hv ha
  obtain ⟨hG,hj,_⟩ := hΦ hr hc hφ hw Z Y S τ a P t (anchorAt v B) hv hB
  have hu := (hr.estimates hc hφ hw Z Y S t (anchorAt v A) d hv le_rfl ha).2.2.2
  have hu' := (hr.estimates hc hφ hw Z Y S t (anchorAt v B) d hv le_rfl hB).2.2.2
  have hv' (x) : ‖U B x‖ ≤ M :=
    (norm_le_norm_sub_add _ (stateMatrix γ (reference γ))).trans
      (add_le_add (hr.matrix_near hc hφ hw Z Y S t (anchorAt v B) hv le_rfl hB x) le_rfl)
  let c := fun A => sliceVelocity γ H₀ φ w Z Y S τ a P t (anchorAt v A)
  have hq := sliceQ_spec hφ hw Y v
  have hd : (∫ x, ‖F A x - F B x‖) ≤ (2*D*K*J*positiveTotal v.2.1) * ‖A-B‖ := by
    have h := mix_change (sliceQ φ w Y v) (c A) (c B) (sliceField γ H₀ w Z S t v)
      (fun i => (hq i).2.1) (fun i => (hq i).2.2.1)
      (anchor_velocity hr hc hφ hw Z Y S t v hv ha hB hg τ a P)
      (fun i => (hb _ (sliceField_label (w := w) hc Z S t (hv.trans hr.small) i)).1)
    rw [sliceQ_total hφ hw] at h
    exact h.trans_eq (by ring)
  have hcont : Continuous (U A) :=
    continuous_iff_continuousAt.mpr fun x => (hu.slice.1 x).continuousAt
  have hcont' : Continuous (U B) :=
    continuous_iff_continuousAt.mpr fun x => (hu'.slice.1 x).continuousAt
  have he := mean_flux_difference hcont hcont' hF hG hi hj zero_le_two (norm_nonneg (A-B))
    hM.le hv' (anchor_matrix hr hc hφ hw Z Y S t v hv ha hB) hf hd
  exact he.trans_eq (by change (2 * (E*positiveTotal v.2.1) + _)*_ = _; ring)


end RateMap
end Glass.Reverse12.Weighted

