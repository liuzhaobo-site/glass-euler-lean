import Next.SliceVelocity
import Paper.Sections.FluxIntegral

/-! §§7.2,8.2. A whole-line bound for the instantaneous flux field,
uniform over mesh widths, partitions, launch steps and admissible states. -/
open Set Metric MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem slicePhi_bound {γ : ℝ} (hg : 1 < γ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {r δ C K D : ℝ}, SpeedRange γ r δ C K D →
      ∀ {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν] {H₀ φ : ℝ → ℝ} {w : ℝ},
      IsCutProfile H₀ → IsLeafKernel φ → 0 < w →
      ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ) (a : ℝ)
        (P : CutPattern L) (t : ℝ) (v : SliceState L κ ν), positiveTotal v.2.1 ≤ δ →
        v.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r →
        let Φ := slicePhi γ H₀ φ w Z Y S τ a P t v
        Continuous Φ ∧ Integrable Φ ∧ (∫ x, ‖Φ x‖) ≤ A * positiveTotal v.2.1 := by
  obtain ⟨J,hJ,hb⟩ := label_bounds hg
  refine ⟨2 * J,by positivity,?_⟩
  intro r δ C K D hs L κ ν _ _ H₀ φ w hc hφ hw Z Y S τ a P t v hv hm
  have hq := sliceQ_spec hφ hw Y v
  have hvel (i) := (hs.velocity_bound hg hc hφ hw Z Y S τ a P t v hv hm i).trans
    (by norm_num : (3:ℝ)/2 ≤ 2)
  have hr (i) := (hb _ (sliceField_label (w := w) hc Z S t (hv.trans hs.small) i)).1
  have ht : (∑ i, ∫ x, sliceQ φ w Y v i x) ≤ 2 * (positiveTotal v.2.1 / 2) := by
    rw [sliceQ_total hφ hw Y v,mul_div_cancel₀ _ two_ne_zero]
  obtain ⟨h₁,h₂,h₃⟩ := mixPhi_integral (sliceQ φ w Y v)
    (sliceVelocity γ H₀ φ w Z Y S τ a P t v) (sliceField γ H₀ w Z S t v)
    (fun i => (hq i).1) (fun i => (hq i).2.1) (fun i => (hq i).2.2.1)
    hvel hJ hr ht
  exact ⟨h₁,h₂,h₃.trans_eq (by ring)⟩

end Glass.LeafTable
