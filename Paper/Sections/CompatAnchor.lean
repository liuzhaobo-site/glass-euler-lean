import Paper.Sections.Compatibility
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! §9.3. Recover the compatibility error from its spatial increments
using the weighted zero mean. The inverse acts on the right. -/
open MeasureTheory Set Filter
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {Z E P : ℝ → GasMatrix} {A : GasMatrix} {B : ℝ}

theorem compat_anchor (hz : IntegrableOn Z (Ioo 0 1))
    (he : IntegrableOn (fun y => E y * Z y) (Ioo 0 1))
    (hzero : (∫ y in Ioo (0:ℝ) 1, E y * Z y) = 0)
    (ha : (∫ y in Ioo (0:ℝ) 1, Z y) = A) (hu : IsUnit A) (x : ℝ) :
    E x = ∫ y in Ioo (0:ℝ) 1, (E x - E y) * Z y * A⁻¹ := by
  let L := ContinuousLinearMap.mul ℝ GasMatrix (E x)
  let R := (ContinuousLinearMap.mul ℝ GasMatrix).flip A⁻¹
  have hi : IntegrableOn (fun y => E x * Z y) (Ioo 0 1) := L.integrable_comp hz
  have h₁ : (∫ y in Ioo (0:ℝ) 1, E x * Z y) = E x * ∫ y in Ioo (0:ℝ) 1, Z y :=
    L.integral_comp_comm hz
  have h₂ : (∫ y in Ioo (0:ℝ) 1, (E x * Z y - E y * Z y) * A⁻¹) =
      (∫ y in Ioo (0:ℝ) 1, E x * Z y - E y * Z y) * A⁻¹ :=
    R.integral_comp_comm (hi.sub he)
  simp_rw [sub_mul (E x)]
  rw [h₂,integral_sub hi he,hzero,sub_zero,h₁,ha,
    Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det A).mp hu)]

private theorem unit_interval_volume : volume.real (Ioo (0:ℝ) 1) = 1 := by simp [Measure.real]

theorem compat_anchor_l1 (hz : IntegrableOn Z (Ioo 0 1))
    (he : IntegrableOn (fun y => E y * Z y) (Ioo 0 1))
    (hzero : (∫ y in Ioo (0:ℝ) 1, E y * Z y) = 0)
    (ha : (∫ y in Ioo (0:ℝ) 1, Z y) = A) (hu : IsUnit A)
    (hZ : ∀ y ∈ Ioo (0:ℝ) 1, ‖Z y‖ ≤ B) (hA : ‖A⁻¹‖ ≤ B)
    (hi : IntegrableOn E (Ioo 0 1)) (hp : IntegrableOn P (Ioo 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, E x - E y = P x - P y) :
    (∫ x in Ioo (0:ℝ) 1, ‖E x‖) ≤ 2*B^2 * ∫ x in Ioo (0:ℝ) 1, ‖P x‖ := by
  have hb := (norm_nonneg _).trans hA
  let J := ∫ y in Ioo (0:ℝ) 1, ‖P y‖
  have hpt (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : ‖E x‖ ≤ B^2 * (‖P x‖ + J) := by
    have ht : IntegrableOn (fun y => ‖P x‖ + ‖P y‖) (Ioo (0:ℝ) 1) :=
      (integrable_const _).add hp.norm
    have heq : (∫ y in Ioo (0:ℝ) 1, B^2 * (‖P x‖ + ‖P y‖)) = B^2 * (‖P x‖ + J) := by
      rw [integral_const_mul,integral_add (integrable_const _) hp.norm,
        setIntegral_const,unit_interval_volume,one_smul]
    rw [compat_anchor hz he hzero ha hu x,←heq]
    apply norm_integral_le_of_norm_le (ht.const_mul (B^2))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [hd x hx y hy]
    calc
      _ ≤ ‖(P x - P y) * Z y‖ * ‖A⁻¹‖ := norm_mul_le _ _
      _ ≤ ((‖P x‖ + ‖P y‖) * B) * B := by
        apply mul_le_mul _ hA (norm_nonneg _) (by positivity)
        exact (norm_mul_le _ _).trans
          (mul_le_mul (norm_sub_le _ _) (hZ y hy) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  calc
    _ ≤ ∫ x in Ioo (0:ℝ) 1, B^2 * (‖P x‖ + J) := by
      apply integral_mono_ae hi.norm ((hp.norm.add (integrable_const J)).const_mul _)
      exact (ae_restrict_mem measurableSet_Ioo).mono hpt
    _ = _ := by
      rw [integral_const_mul,integral_add hp.norm (integrable_const _),setIntegral_const,
        unit_interval_volume,one_smul]
      unfold J
      ring

theorem compatError_anchor {U Φ : ℝ → ℝ → GasMatrix} {s : ℝ}
    (hz : IntegrableOn (U s) (Ioo 0 1))
    (hi : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), IsUnit (U s x))
    (ht : IntegrableOn (matrixTime U s) (Ioo 0 1))
    (hf : IntegrableOn (fun x => U s x * Φ s x) (Ioo 0 1))
    (hm : (∫ x in Ioo (0:ℝ) 1, matrixTime U s x) =
      -(∫ x in Ioo (0:ℝ) 1, U s x * Φ s x))
    (ha : (∫ y in Ioo (0:ℝ) 1, U s y) = A) (hu : IsUnit A) (x : ℝ) :
    compatError U Φ s x =
      ∫ y in Ioo (0:ℝ) 1, (compatError U Φ s x - compatError U Φ s y) * U s y * A⁻¹ := by
  refine compat_anchor hz ?_ (compat_mean hi ht hf hm) ha hu x
  apply (ht.add hf).congr
  filter_upwards [hi] with y hy
  simp only [Pi.add_apply,compatError,mul_assoc,Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hy),mul_one]

end Glass
