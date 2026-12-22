import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory

namespace Glass.Tilt

/-- A unit initial slope which vanishes beyond distance one from the endpoint. -/
theorem end_ramp :
    ∃ r : ℝ → ℝ, ContDiff ℝ 1 r ∧ r 0 = 0 ∧ deriv r 0 = 1 ∧
      (∀ t, |deriv r t| ≤ 1) ∧ (∀ t ≥ 1, deriv r t = 0) ∧
      ∀ t ≥ 0, |r t| ≤ 1 := by
  let f : ℝ → ℝ := fun t => max (1 - |t|) 0
  let r : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, f s
  have hc : Continuous f := (continuous_const.sub continuous_id.abs).max continuous_const
  have hd (t : ℝ) : HasDerivAt r (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : deriv r = f := funext fun t => (hd t).deriv
  have hb (t : ℝ) : |f t| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ f t from le_max_right _ _)]
    exact max_le (sub_le_self _ (abs_nonneg t)) zero_le_one
  have hz (t : ℝ) (ht : 1 ≤ t) : f t = 0 :=
    max_eq_right (sub_nonpos.mpr (ht.trans (le_abs_self t)))
  refine ⟨r,contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, he.symm ▸ hc⟩,
    intervalIntegral.integral_same, ?_, ?_, ?_, ?_⟩
  · simp [he, f]
  · rw [he]
    exact hb
  · rw [he]
    exact hz
  intro t ht
  have hsmall (x : ℝ) (hx : 0 ≤ x) : |r x| ≤ x := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := x) (C := 1) (f := f)
      (fun s _ => by simpa only [Real.norm_eq_abs] using hb s)
    simpa only [r, Real.norm_eq_abs, sub_zero, one_mul, abs_of_nonneg hx] using h
  rcases le_total t 1 with h | h
  · exact (hsmall t ht).trans h
  have htale : EqOn f (fun _ => 0) (uIcc 1 t) := by
    rw [uIcc_of_le h]
    exact fun s hs => hz s hs.1
  have hr : r t = r 1 := by
    unfold r
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 t),
      intervalIntegral.integral_congr htale, intervalIntegral.integral_zero, add_zero]
  rw [hr]
  exact hsmall 1 zero_le_one

end Glass.Tilt
