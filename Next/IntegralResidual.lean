import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Integration of the uniform residual of the characteristic derivative. -/
namespace Glass.Tilt

theorem interval_residual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {h t C u : ℝ} (hh : 0 ≤ h) (ht : t ∈ Set.Icc (-h) h)
    (hc : 0 ≤ C) {f g d : ℝ → E} (hf : Continuous f) (hg : Continuous g)
    (hd : Continuous d) (hb : ∀ s ∈ Set.Icc (-h) h, ‖f s - g s - u • d s‖ ≤ C) :
    ‖(∫ s in (0:ℝ)..t, f s) - (∫ s in (0:ℝ)..t, g s) -
      u • (∫ s in (0:ℝ)..t, d s)‖ ≤ C*h := by
  have h₀ : (0:ℝ) ∈ Set.Icc (-h) h := ⟨neg_nonpos.mpr hh, hh⟩
  have hfg : Continuous (fun s => f s - g s) := hf.sub hg
  have hud : Continuous (fun s => u • d s) := continuous_const.smul hd
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    ← intervalIntegral.integral_smul u d,
    ← intervalIntegral.integral_sub (hfg.intervalIntegrable _ _) (hud.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => f s - g s - u • d s) (C := C)
    (fun s hs => hb s (Set.uIcc_subset_Icc h₀ ht (Set.uIoc_subset_uIcc hs)))).trans
      (mul_le_mul_of_nonneg_left ?_ hc)
  rw [sub_zero, abs_le]
  exact ht

end Glass.Tilt
