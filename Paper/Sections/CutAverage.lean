import Paper.Sections.Compatibility
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! §7.4. Integrated cut correction per unit mass, including empty
groups and vanishing masses. -/
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

def cutAverage {ι : Type} [Fintype ι] (m : ι → ℝ) (q : ι → ℝ → ℝ)
    (Z : ℝ → GasMatrix) (T : ι → GasMatrix) : GasMatrix :=
  (∑ i, m i)⁻¹ • ∑ i, ∫ x, q i x • (Z x * T i * (Z x)⁻¹)

variable {ι : Type} {m : ι → ℝ} {q : ι → ℝ → ℝ}
    {Z : ℝ → GasMatrix} {T : ι → GasMatrix} {M C : ℝ}

private theorem cut_integrand_bound {z D : GasMatrix} {a : ℝ}
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hz : ‖z‖ ≤ M) (hi : ‖z⁻¹‖ ≤ M) :
    ‖a • (z * D * z⁻¹)‖ ≤ a * (M^2 * ‖D‖) := by
  rw [norm_smul,Real.norm_of_nonneg ha]
  apply mul_le_mul_of_nonneg_left _ ha
  calc
    _ ≤ ‖z * D‖ * ‖z⁻¹‖ := norm_mul_le _ _
    _ ≤ (M * ‖D‖) * M := mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))) hi
      (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem cut_average_integrable (hn : ∀ i x, 0 ≤ q i x) (hi : ∀ i, Integrable (q i))
    (hc : Continuous Z) (hu : ∀ x, IsUnit (Z x)) (hM : 0 ≤ M)
    (hz : ∀ x, ‖Z x‖ ≤ M) (hz' : ∀ x, ‖(Z x)⁻¹‖ ≤ M) (i : ι) (D : GasMatrix) :
    Integrable (fun x => q i x • (Z x * D * (Z x)⁻¹)) := by
  have hc' : Continuous (fun x => (Z x)⁻¹) := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact continuous_iff_continuousAt.mpr fun x =>
      (differentiableAt_inverse (𝕜 := ℝ) (hu x)).continuousAt.comp hc.continuousAt
  apply ((hi i).mul_const (M^2 * ‖D‖)).mono'
    ((hi i).aestronglyMeasurable.smul
      ((hc.mul (continuous_const (y := D))).mul hc').aestronglyMeasurable)
  exact ae_of_all _ fun x => cut_integrand_bound (hn i x) hM (hz x) (hz' x)

variable [Fintype ι]

theorem cut_average_smul (hn : ∀ i x, 0 ≤ q i x) (hi : ∀ i, Integrable (q i))
    (hm : ∀ i, (∫ x, q i x) = m i) (Z : ℝ → GasMatrix) (T : ι → GasMatrix) :
    (∑ i, m i) • cutAverage m q Z T =
      ∑ i, ∫ x, q i x • (Z x * T i * (Z x)⁻¹) := by
  by_cases h : (∑ i, m i) = 0
  · have hp (i : ι) : 0 ≤ m i := (integral_nonneg (hn i)).trans_eq (hm i)
    rw [h,zero_smul]
    symm
    apply Finset.sum_eq_zero
    intro i hi'
    have h₀ : (∫ x, q i x) = 0 := by
      rw [hm]
      exact le_antisymm ((Finset.single_le_sum (f := m) (fun j _ => hp j) hi').trans_eq h)
        (hp i)
    have he := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (hn i)) (hi i)).mp h₀
    rw [← integral_zero ℝ GasMatrix]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx,Pi.zero_apply,zero_smul]
  exact smul_inv_smul₀ h _

theorem cut_average_bound (hn : ∀ i x, 0 ≤ q i x) (hi : ∀ i, Integrable (q i))
    (hm : ∀ i, (∫ x, q i x) = m i) (hM : 0 ≤ M)
    (hz : ∀ x, ‖Z x‖ ≤ M) (hz' : ∀ x, ‖(Z x)⁻¹‖ ≤ M)
    (hC : 0 ≤ C) (ht : (∑ i, m i * ‖T i‖) ≤ (∑ i, m i) * C) :
    ‖cutAverage m q Z T‖ ≤ M^2 * C := by
  have hp (i : ι) : 0 ≤ m i := (integral_nonneg (hn i)).trans_eq (hm i)
  have hsum : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => hp i
  rcases hsum.eq_or_lt with h|h
  · simp only [cutAverage,← h,inv_zero,zero_smul,norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ h
  rw [← Real.norm_of_nonneg h.le,← norm_smul,cut_average_smul hn hi hm,
    Real.norm_of_nonneg h.le]
  calc
    _ ≤ ∑ i, m i * (M^2 * ‖T i‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have hi' := (hi i).mul_const (M^2 * ‖T i‖)
      apply (norm_integral_le_of_norm_le hi' _).trans_eq
      · rw [integral_mul_const,hm]
      exact ae_of_all _ fun x => cut_integrand_bound (hn i x) hM (hz x) (hz' x)
    _ = M^2 * ∑ i, m i * ‖T i‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ M^2 * ((∑ i, m i) * C) := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _ = _ := by ring

end Glass
