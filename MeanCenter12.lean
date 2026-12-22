import MeanCovariance12
open MeasureTheory Set Real
noncomputable section
namespace Glass.New12

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem centered_abs_le {f : ℝ → ℝ} (hf : Integrable f μ) (c : ℝ) :
    (∫ x, |f x-∫ y, f y ∂μ| ∂μ) ≤ 2*(∫ x, |f x-c| ∂μ) := by
  let a := ∫ y, f y ∂μ
  have hfa : Integrable (fun x => |f x-a|) μ := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hf.sub (integrable_const a)).norm
  have hfc : Integrable (fun x => |f x-c|) μ := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hf.sub (integrable_const c)).norm
  have hAc : |a-c| ≤ ∫ x, |f x-c| ∂μ := by
    have h := norm_integral_le_integral_norm (μ := μ) (fun x => f x-c)
    rw [integral_sub hf (integrable_const c),integral_const] at h
    simpa only [Real.norm_eq_abs,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,a] using h
  change (∫ x, |f x-a| ∂μ) ≤ _
  refine (integral_mono hfa (hfc.add (integrable_const |a-c|)) ?_).trans ?_
  · intro x
    have h := abs_sub_le (f x) c a
    rwa [abs_sub_comm c a] at h
  · change (∫ x, |f x-c|+|a-c| ∂μ) ≤ _
    rw [integral_add hfc (integrable_const _),integral_const]
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    linarith

theorem centered_sq_le {f : ℝ → ℝ} (hf : Integrable f μ)
    (hf₂ : Integrable (fun x => (f x)^2) μ) (c : ℝ) :
    (∫ x, (f x-∫ y, f y ∂μ)^2 ∂μ) ≤ ∫ x, (f x-c)^2 ∂μ := by
  let a := ∫ y, f y ∂μ
  have h := (centered_product hf hf (by simpa only [pow_two] using hf₂)).2
  simp only [← pow_two] at h
  change (∫ x, (f x-a)^2 ∂μ) = (∫ x, (f x)^2 ∂μ)-a^2 at h
  rw [h]
  have hi : (fun x => (f x-c)^2) = fun x => (f x)^2-2*c*f x+c^2 := by funext x; ring
  have hc := hf.const_mul (2*c)
  have hsub : Integrable (fun x => (f x)^2-2*c*f x) μ := hf₂.sub hc
  rw [hi,integral_add hsub (integrable_const _),integral_sub hf₂ hc,integral_const_mul,integral_const]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  change _-a^2 ≤ _-2*c*a+c^2
  nlinarith [sq_nonneg (a-c)]

end Glass.New12
