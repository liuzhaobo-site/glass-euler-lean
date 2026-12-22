import Paper.Sections.StateInverse
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! §9.3. Transfer the compatibility defect E through the derivative of the
inverse state chart. The bound is uniform over the closed matrix ball. -/
open MeasureTheory Real Filter Metric
open scoped Matrix.Norms.Operator ContDiff Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem flux_derivative_bound (γ : ℝ) (p : State) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ Z : GasMatrix, ‖Z - stateMatrix γ p‖ ≤ r →
      ∀ E : GasMatrix, ‖fderiv ℝ (stateMatrixInverse γ) Z (E * Z)‖ ≤ C * ‖E‖ := by
  let P := stateMatrix γ p
  let F := fderiv ℝ (stateMatrixInverse γ)
  have hh : P 0 0 ≠ 0 :=
    (exp_pos (alpha γ * log (pressure γ p) + beta γ * entropy γ p)).ne'
  have hs : P 2 2 ≠ 0 := (exp_pos (entropy γ p)).ne'
  have hd : ContDiffAt ℝ 1 (stateMatrixInverse γ) P :=
    (stateMatrixInverse_smooth γ hh hs).of_le (by decide)
  have hc : ContinuousAt (fun Z => ‖F Z‖ * ‖Z‖) P :=
    (hd.continuousAt_fderiv one_ne_zero).norm.mul continuousAt_id.norm
  let C := ‖F P‖ * ‖P‖ + 1
  have he : ∀ᶠ Z in 𝓝 P, ‖F Z‖ * ‖Z‖ < C :=
    hc.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp he
  refine ⟨r,C,hr,by unfold C; positivity,?_⟩
  intro Z hZ E
  have hz : ‖F Z‖ * ‖Z‖ ≤ C :=
    (hb (show Z ∈ closedBall P r by rw [mem_closedBall,dist_eq_norm]; exact hZ)).le
  calc
    _ ≤ ‖F Z‖ * ‖E * Z‖ := (F Z).le_opNorm _
    _ ≤ ‖F Z‖ * (‖E‖ * ‖Z‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖F Z‖ * ‖Z‖ * ‖E‖ := by ring
    _ ≤ C * ‖E‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)

/-- Both the weighted L¹ estimate and the tested vector integral hold for
arbitrary measures, including the restriction of spacetime volume. -/
theorem flux_derivative_integral (γ : ℝ) (p : State) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) (Z E : α → GasMatrix)
      (φ : α → ℝ) (B : ℝ), AEStronglyMeasurable Z μ → Integrable E μ →
      AEStronglyMeasurable φ μ → (∀ᵐ x ∂μ, ‖Z x - stateMatrix γ p‖ ≤ r) →
      (∀ᵐ x ∂μ, |φ x| ≤ B) →
      let F := fun x => φ x • fderiv ℝ (stateMatrixInverse γ) (Z x) (E x * Z x)
      Integrable F μ ∧ (∫ x, ‖F x‖ ∂μ) ≤ B * C * (∫ x, ‖E x‖ ∂μ) ∧
        ‖∫ x, F x ∂μ‖ ≤ B * C * (∫ x, ‖E x‖ ∂μ) := by
  obtain ⟨r,C,hr,hC,h⟩ := flux_derivative_bound γ p
  refine ⟨r,C,hr,hC,?_⟩
  intro α _ μ Z E φ B hZ hE hφ hrZ hB F
  let _ : MeasurableSpace GasMatrix := borel GasMatrix
  let _ : BorelSpace GasMatrix := ⟨rfl⟩
  have hm : AEStronglyMeasurable (fun x => fderiv ℝ (stateMatrixInverse γ) (Z x)) μ :=
    ((measurable_fderiv ℝ (stateMatrixInverse γ)).comp_aemeasurable
      hZ.aemeasurable).aestronglyMeasurable
  have he : Continuous (fun y : (GasMatrix →L[ℝ] State) × GasMatrix => y.1 y.2) :=
    continuous_fst.clm_apply continuous_snd
  have hmeas : AEStronglyMeasurable F μ :=
    hφ.smul (he.comp_aestronglyMeasurable (hm.prodMk (hE.aestronglyMeasurable.mul hZ)))
  have hb : ∀ᵐ x ∂μ, ‖F x‖ ≤ B * C * ‖E x‖ := by
    filter_upwards [hrZ,hB] with x hx hx'
    unfold F
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul hx' (h (Z x) hx (E x)) (norm_nonneg _) ((abs_nonneg _).trans hx')
  have hi := (hE.norm.const_mul (B * C)).mono' hmeas hb
  have hle := integral_mono_ae hi.norm (hE.norm.const_mul (B * C)) hb
  rw [integral_const_mul] at hle
  exact ⟨hi, hle, (norm_integral_le_integral_norm F).trans hle⟩

end Glass
