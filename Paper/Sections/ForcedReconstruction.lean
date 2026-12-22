import Paper.Sections.Compatibility
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
set_option backward.isDefEq.respectTransparency false

theorem forced_reconstruction {Z R F : ℝ → GasMatrix} {A : GasMatrix} {δ M : ℝ}
    (hz : ∀ x, HasDerivAt Z (Z x * R x + F x) x)
    (hr : Continuous R) (hi : Integrable R) (hδ : (∫ x, ‖R x‖) ≤ δ)
    (hf : Continuous F) (hfi : Integrable F) (hM : (∫ x, ‖F x‖) ≤ M)
    (hs : δ ≤ 1/2) (ha : (∫ y in Ioo (0:ℝ) 1, Z y) = A) (x : ℝ) :
    ‖Z x‖ ≤ 2 * (‖A‖ + M) := by
  let J := Icc (min 0 x) (max 1 x)
  have hx : x ∈ J := ⟨min_le_right ..,le_max_right ..⟩
  have hj : Ioo (0:ℝ) 1 ⊆ J := fun y hy =>
    ⟨(min_le_left ..).trans hy.1.le,hy.2.le.trans (le_max_left ..)⟩
  have hc : Continuous Z := continuous_iff_continuousAt.mpr (fun t => (hz t).continuousAt)
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ hc.norm.continuousOn
  have hδ' : 0 ≤ δ := (integral_nonneg (fun _ => norm_nonneg _)).trans hδ
  have h (z : ℝ) (hz' : z ∈ J) : ‖Z z - A‖ ≤ ‖Z p‖ * δ + M := by
    have hstep (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) : ‖Z z - Z y‖ ≤ ‖Z p‖ * δ + M := by
      have hsub := uIoc_subset_uIcc.trans (uIcc_subset_Icc (hj hy) hz')
      have hint : IntervalIntegrable (fun x => Z x * R x + F x) volume y z := ((hc.mul hr).add hf).intervalIntegrable y z
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hz t) hint]
      apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      calc
        _ ≤ ∫ t in uIoc y z, ‖Z p‖ * ‖R t‖ + ‖F t‖ := by
          apply integral_mono_ae hint.norm.def' ((hi.norm.integrableOn.const_mul _).add hfi.norm.integrableOn)
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
          exact (norm_add_le _ _).trans (add_le_add_left
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hmax (hsub ht)) (norm_nonneg _))) _)
        _ ≤ ‖Z p‖ * δ + M := by
          rw [integral_add (hi.norm.integrableOn.const_mul _) hfi.norm.integrableOn,integral_const_mul]
          refine add_le_add ?_ ((setIntegral_le_integral hfi.norm
            (Eventually.of_forall fun _ => norm_nonneg _)).trans hM)
          exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral hi.norm
            (Eventually.of_forall fun _ => norm_nonneg _)).trans hδ) (norm_nonneg _)
    have hI : IntegrableOn Z (Ioo (0:ℝ) 1) := (hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
    have hv : volume.real (Ioo (0:ℝ) 1) = 1 := by simp [Measure.real]
    have hrep : Z z - A = ∫ y in Ioo (0:ℝ) 1, Z z - Z y := by
      rw [integral_sub (integrable_const _) hI,ha,setIntegral_const,hv,one_smul]
    rw [hrep]
    apply (norm_integral_le_integral_norm _).trans
    calc
      _ ≤ ∫ _y in Ioo (0:ℝ) 1, ‖Z p‖ * δ + M := by
        apply integral_mono_ae ((integrable_const _).sub hI).norm (integrable_const _)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy using hstep y hy
      _ = _ := by rw [setIntegral_const,hv,one_smul]
  have hl := h p hp
  have hm := mul_le_mul_of_nonneg_left hs (norm_nonneg (Z p))
  exact (show ‖Z x‖ ≤ ‖Z p‖ from hmax hx).trans (by linarith [norm_sub_norm_le (Z p) A])

end Glass
