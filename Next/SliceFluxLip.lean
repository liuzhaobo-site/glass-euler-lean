import Next.FluxDifference
import Next.SlicePhiBound
import Next.SlicePhiLip

/-! §8.4. At fixed resolution, the actual mean term is uniformly Lipschitz
in the evolving centres, balances and spatial mean. -/
open Set Metric MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ w r δ C K D : ℝ} {φ H₀ : ℝ → ℝ}

theorem SpeedRange.flux_lip (h : SpeedRange γ r δ C K D)
    (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
      (a : ℝ) (P : CutPattern L) (t : ℝ) (v v' : SliceState L κ ν),
      positiveTotal v.2.1 ≤ δ → positiveTotal v'.2.1 ≤ δ →
      v.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r →
      v'.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r →
      ‖sliceFlux γ H₀ φ w Z Y S τ a P t v -
        sliceFlux γ H₀ φ w Z Y S τ a P t v'‖ ≤ A * dist v v' := by
  obtain ⟨A,hA,hΦ⟩ := slicePhi_bound hg
  obtain ⟨J,hJ,hZ⟩ := h.matrix_lip L κ ν hg hc hφ hw h.mass.le le_rfl
  obtain ⟨E,hE,he⟩ := h.phi_lip L κ ν hg hc hφ hw
  let B := C * δ + r + ‖stateMatrix γ (reference γ)‖
  have hB : 0 ≤ B := by
    have hδ := h.mass
    have hr := h.radius
    have hC := h.bound
    unfold B
    positivity
  refine ⟨J * (A*δ) + B * E,add_nonneg (mul_nonneg hJ.le (mul_nonneg hA.le h.mass.le))
    (mul_nonneg hB hE),?_⟩
  intro Z Y S τ a P t v v' hv hv' hm hm'
  obtain ⟨hF,hi,hf⟩ := hΦ h hc hφ hw Z Y S τ a P t v hv hm
  obtain ⟨hG,hj,_⟩ := hΦ h hc hφ hw Z Y S τ a P t v' hv' hm'
  have hu := (h.estimates hc hφ hw Z Y S t v δ hv le_rfl hm).2.2.2
  have hu' := (h.estimates hc hφ hw Z Y S t v' δ hv' le_rfl hm').2.2.2
  refine mean_flux_difference
    (continuous_iff_continuousAt.mpr fun x => (hu.slice.1 x).continuousAt)
    (continuous_iff_continuousAt.mpr fun x => (hu'.slice.1 x).continuousAt)
    hF hG hi hj hJ.le dist_nonneg hB ?_ (hZ Y S Z t v v' hv hv' hm hm')
    (hf.trans (mul_le_mul_of_nonneg_left hv hA.le)) (he Z Y S τ a P t v v' hv hv' hm hm')
  intro x
  exact (norm_le_norm_sub_add _ (stateMatrix γ (reference γ))).trans
    (add_le_add (h.matrix_near hc hφ hw Z Y S t v' hv' le_rfl hm' x) le_rfl)

end Glass.LeafTable
