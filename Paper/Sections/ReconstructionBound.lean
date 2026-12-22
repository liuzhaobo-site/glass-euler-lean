import Paper.Sections.Compatibility
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
set_option backward.isDefEq.respectTransparency false

theorem reconstruct_bound {Z R : ℝ → GasMatrix} {A : GasMatrix} {δ : ℝ}
    (hz : ∀ x, HasDerivAt Z (Z x * R x) x)
    (hr : Continuous R) (hi : Integrable R) (hδ : (∫ x, ‖R x‖) ≤ δ)
    (hs : δ ≤ 1/2) (ha : (∫ y in Ioo (0:ℝ) 1, Z y) = A) (x : ℝ) :
    ‖Z x - A‖ ≤ 2 * ‖A‖ * δ := by
  let J := Icc (min 0 x) (max 1 x)
  have hx : x ∈ J := ⟨min_le_right ..,le_max_right ..⟩
  have hj : Ioo (0:ℝ) 1 ⊆ J := fun y hy =>
    ⟨(min_le_left ..).trans hy.1.le,hy.2.le.trans (le_max_left ..)⟩
  have hc : Continuous Z := continuous_iff_continuousAt.mpr (fun t => (hz t).continuousAt)
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ hc.norm.continuousOn
  have hδ' : 0 ≤ δ := (integral_nonneg (fun _ => norm_nonneg _)).trans hδ
  have h (z : ℝ) (hz' : z ∈ J) : ‖Z z - A‖ ≤ ‖Z p‖ * δ := by
    have hstep (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) : ‖Z z - Z y‖ ≤ ‖Z p‖ * δ := by
      have hsub := uIoc_subset_uIcc.trans (uIcc_subset_Icc (hj hy) hz')
      have hint : IntervalIntegrable (fun x => Z x * R x) volume y z := (hc.mul hr).intervalIntegrable y z
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hz t) hint]
      apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      calc
        _ ≤ ∫ t in uIoc y z, ‖Z p‖ * ‖R t‖ := by
          apply integral_mono_ae hint.norm.def' (hi.norm.integrableOn.const_mul _)
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hmax (hsub ht)) (norm_nonneg _))
        _ ≤ ‖Z p‖ * δ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral hi.norm
            (Eventually.of_forall fun _ => norm_nonneg _)).trans hδ) (norm_nonneg _)
    have hI : IntegrableOn Z (Ioo (0:ℝ) 1) := (hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
    have hv : volume.real (Ioo (0:ℝ) 1) = 1 := by simp [Measure.real]
    have hrep : Z z - A = ∫ y in Ioo (0:ℝ) 1, Z z - Z y := by
      rw [integral_sub (integrable_const _) hI,ha,setIntegral_const,hv,one_smul]
    rw [hrep]
    apply (norm_integral_le_integral_norm _).trans
    calc
      _ ≤ ∫ _y in Ioo (0:ℝ) 1, ‖Z p‖ * δ := by
        apply integral_mono_ae ((integrable_const _).sub hI).norm (integrable_const _)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy using hstep y hy
      _ = _ := by rw [setIntegral_const,hv,one_smul]
  have hsmall : ‖Z p‖ ≤ 2 * ‖A‖ := by
    have hl := (h p hp).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
    linarith [norm_sub_norm_le (Z p) A]
  exact (h x hx).trans (mul_le_mul_of_nonneg_right hsmall hδ')

end Glass
