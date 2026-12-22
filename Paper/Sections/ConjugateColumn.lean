import Paper.Sections.Compatibility
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! §7.2, the integrated conjugated column. All bounds use the row-sum
operator norm. The reference state need not be an exact spatial mean. -/
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Glass.gasMatrixOpTopology

theorem gasMatrix_entry_le (A : GasMatrix) (i j : Fin 3) :
    |A i j| ≤ ‖A‖ := by
  rw [← Real.norm_eq_abs, ← coe_nnnorm, ← coe_nnnorm A, NNReal.coe_le_coe,
    Matrix.linfty_opNNNorm_def]
  apply le_trans _ (Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => ‖A i j‖₊)
    (fun _ _ => zero_le) (Finset.mem_univ j)

private theorem norm_sandwich {B : ℝ} {U V : GasMatrix}
    (hU : ‖U‖ ≤ B) (hV : ‖V‖ ≤ B) (R : GasMatrix) :
    ‖U * R * V‖ ≤ B ^ 2 * ‖R‖ := by
  have hB := (norm_nonneg U).trans hU
  calc
    _ ≤ ‖U * R‖ * ‖V‖ := norm_mul_le _ _
    _ ≤ (B * ‖R‖) * B := by
      apply mul_le_mul _ hV (norm_nonneg _) (by positivity)
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
    _ = _ := by ring

/-- For the gas Lie algebra the third coordinate is the (0,1) entry. -/
theorem column_third_error {P Q : GasMatrix} {ε : ℝ} (h : ‖P - Q‖ ≤ ε) :
    |P 0 1 - Q 0 1| ≤ ε :=
  (gasMatrix_entry_le (P-Q) 0 1).trans h

/-- Uniform perturbation of the conjugating matrix and its inverse. -/
theorem conjugate_difference {B δ : ℝ} {A Z R : GasMatrix}
    (hB : 1 ≤ B) (ha : IsUnit A) (hz : IsUnit Z)
    (ha₁ : ‖A‖ ≤ B) (ha₂ : ‖A⁻¹‖ ≤ B)
    (hz₂ : ‖Z⁻¹‖ ≤ B) (hr : ‖R‖ ≤ B) (hd : ‖Z-A‖ ≤ δ) :
    ‖Z * R * Z⁻¹ - A * R * A⁻¹‖ ≤ 2 * B ^ 4 * δ := by
  have hb : 0 ≤ B := zero_le_one.trans hB
  have he : Z⁻¹ - A⁻¹ = Z⁻¹ * (A - Z) * A⁻¹ := by
    rw [mul_sub,sub_mul,mul_assoc Z⁻¹ A,Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp ha), Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hz),mul_one,one_mul]
  have hi : ‖Z⁻¹ - A⁻¹‖ ≤ B ^ 2 * δ := by
    rw [he]
    apply (norm_sandwich hz₂ ha₂ _).trans
    rw [norm_sub_rev A]
    exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)
  have hδ := (norm_nonneg _).trans hd
  have h₁ : ‖(Z-A) * R * Z⁻¹‖ ≤ B ^ 4 * δ := by
    calc
      _ ≤ ‖(Z-A) * R‖ * ‖Z⁻¹‖ := norm_mul_le _ _
      _ ≤ (δ * B) * B := by
        apply mul_le_mul _ hz₂ (norm_nonneg _) (by positivity)
        exact (norm_mul_le _ _).trans (mul_le_mul hd hr (norm_nonneg _) hδ)
      _ = B ^ 2 * δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by decide)) hδ
  have h₂ : ‖A * R * (Z⁻¹ - A⁻¹)‖ ≤ B ^ 4 * δ := by
    calc
      _ ≤ ‖A * R‖ * ‖Z⁻¹ - A⁻¹‖ := norm_mul_le _ _
      _ ≤ (B * B) * (B ^ 2 * δ) := by
        apply mul_le_mul _ hi (norm_nonneg _) (by positivity)
        exact (norm_mul_le _ _).trans (mul_le_mul ha₁ hr (norm_nonneg _) hb)
      _ = _ := by ring
  rw [show Z * R * Z⁻¹ - A * R * A⁻¹ =
    (Z-A) * R * Z⁻¹ + A * R * (Z⁻¹ - A⁻¹) by noncomm_ring]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- Stability of the full integrated column under an L¹ generator error
and a uniform error of the state. -/
theorem conjugate_column {B δ η : ℝ} {A R₀ : GasMatrix}
    {Z D : ℝ → GasMatrix} {φ : ℝ → ℝ}
    (hB : 1 ≤ B) (ha : IsUnit A) (hz : ∀ x, IsUnit (Z x)) (hc : Continuous Z)
    (ha₁ : ‖A‖ ≤ B) (ha₂ : ‖A⁻¹‖ ≤ B) (hr : ‖R₀‖ ≤ B)
    (hz₁ : ∀ x, ‖Z x‖ ≤ B) (hz₂ : ∀ x, ‖(Z x)⁻¹‖ ≤ B) (hd : ∀ x, ‖Z x-A‖ ≤ δ)
    (hD : Integrable D) (hp : Integrable φ) (hn : ∀ x, 0 ≤ φ x)
    (hi : (∫ x, φ x) = 1) (he : (∫ x, ‖D x - φ x • R₀‖) ≤ η) :
    Integrable (fun x => Z x * D x * (Z x)⁻¹) ∧
    ‖(∫ x, Z x * D x * (Z x)⁻¹) - A * R₀ * A⁻¹‖ ≤ B ^ 2 * η + 2 * B ^ 4 * δ := by
  have hc' : Continuous (fun x => (Z x)⁻¹) := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact continuous_iff_continuousAt.mpr fun x =>
      (differentiableAt_inverse (𝕜 := ℝ) (hz x)).continuousAt.comp (hc.continuousAt)
  have hI : Integrable (fun x => Z x * D x * (Z x)⁻¹) := by
    apply (hD.norm.const_mul (B ^ 2)).mono'
      ((hc.aestronglyMeasurable.mul hD.aestronglyMeasurable).mul hc'.aestronglyMeasurable)
    exact ae_of_all _ fun x => norm_sandwich (hz₁ x) (hz₂ x) _
  refine ⟨hI,?_⟩
  let C := A * R₀ * A⁻¹
  have hC : (∫ x, φ x • C) = A * R₀ * A⁻¹ := by
    rw [integral_smul_const, hi, one_smul]
  have he' := (hD.sub (hp.smul_const R₀)).norm.const_mul (B ^ 2)
  have hφ := hp.mul_const (2 * B ^ 4 * δ)
  rw [← hC, ← integral_sub hI (hp.smul_const C)]
  apply le_trans (norm_integral_le_of_norm_le (he'.add hφ) _)
  · simp only [Pi.add_apply]
    rw [integral_add he' hφ,integral_const_mul,integral_mul_const,hi,one_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left he (sq_nonneg _)) _
  · refine ae_of_all _ fun x => ?_
    have h₁ := norm_sandwich (hz₁ x) (hz₂ x) (D x - φ x • R₀)
    have h₂ := conjugate_difference hB ha (hz x) ha₁ ha₂ (hz₂ x) hr (hd x)
    have h₃ : ‖φ x • (Z x * R₀ * (Z x)⁻¹ - C)‖ ≤ φ x * (2 * B ^ 4 * δ) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hn x)]
      exact mul_le_mul_of_nonneg_left h₂ (hn x)
    have h := (norm_add_le _ _).trans (add_le_add h₁ h₃)
    simpa only [Pi.add_apply, Pi.sub_apply, mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,smul_sub,
      sub_add_sub_cancel] using h

end Glass
