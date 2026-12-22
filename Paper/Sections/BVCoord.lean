import Paper.Sections.TimeLip
import Paper.Sections.Weighted

/-! Distributional BV of the conserved state, §3.2. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace Glass

variable {γ L ρ h T C : ℝ} {t : ℝ} {U : Path} {p : State}

theorem coordinate_translation {f : Profile} (i : Fin 3) (hh : 0 < h) (hl : h < L)
    (hr : 0 < ρ) (ht : tv L f ≤ ENNReal.ofReal ρ) :
    (∫ x in Ioo 0 (L-h), |f (x+h) i - f x i|) ≤ ρ*h := by
  let e := (EuclideanSpace.proj i : State →L[ℝ] ℝ)
  have hi := tv_difference_integrable hh.le ht
  rw [mul_comm]
  refine le_trans (integral_mono (e.integrable_comp hi).abs hi.norm ?_) (tv_translation hh hl hr ht)
  intro x
  exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (f (x+h) - f x) i)

theorem flux_translation (i : Fin 3) (hh : 0 < h)
    (hi : Integrable (meanSlope γ h U t) (dx (L-h)))
    (ht : (∫ x, ‖meanSlope γ h U t x‖ ∂dx (L-h)) ≤ C) :
    (∫ x in Ioo 0 (L-h), |flux γ (U t (x+h)) i - flux γ (U t x) i|) ≤ C*h := by
  have hz (x : ℝ) : |flux γ (U t (x+h)) i - flux γ (U t x) i| =
      h * ‖meanSlope γ h U t x i‖ := by
    rw [meanSlope,PiLp.smul_apply,smul_eq_mul, norm_mul,Real.norm_of_nonneg (inv_pos.mpr hh).le,
      ← mul_assoc,mul_inv_cancel₀ hh.ne',one_mul,PiLp.sub_apply,Real.norm_eq_abs,abs_sub_comm]
  simp_rw [hz]
  rw [integral_const_mul,mul_comm C]
  apply mul_le_mul_of_nonneg_left _ hh.le
  exact (integral_mono (((EuclideanSpace.proj i : State →L[ℝ] ℝ).integrable_comp hi).norm)
    hi.norm (fun x => PiLp.norm_apply_le (meanSlope γ h U t x) i)).trans ht

end Glass
