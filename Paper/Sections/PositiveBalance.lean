import Paper.Sections.AllocationSigns
import Paper.Sections.BirthFactor
import Paper.Sections.Rate

/-! §8.2. Extract the factors from estimates on the signed balance
before taking its positive part. A compensator may have crossed zero. -/
open Set Real MeasureTheory Filter
namespace Glass
variable {s t D : ℝ} {m G r b : ℝ → ℝ}

theorem positive_balance_upper (hst : s ≤ t) (ha : AbsolutelyContinuousOnInterval m s t)
    (hr : IntervalIntegrable r volume s t) (hk : (∫ x in s..t, |r x|) ≤ D)
    (hd : ∀ᵐ x ∂volume.restrict (Icc s t), deriv m x ≤ r x * max (m x) 0) :
    max (m t) 0 ≤ exp D * max (m s) 0 := by
  let E := {x | 0 < m x}
  have he : MeasurableSet (Icc s t ∩ E) := by
    have hc := ha.continuousOn
    rw [uIcc_of_le hst] at hc
    have h := (hc.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Iic (a := (0:ℝ)))).measurableSet
    rw [show Icc s t ∩ E = Icc s t \ (Icc s t ∩ m ⁻¹' Iic 0) by ext; simp [E]]
    exact measurableSet_Icc.diff h
  have hi : IntervalIntegrable ((Icc s t ∩ E).indicator r) volume s t :=
    ⟨hr.1.indicator he,hr.2.indicator he⟩
  have hbound : (∫ x in s..t, E.indicator r x) ≤ D := by
    rw [show (∫ x in s..t, E.indicator r x) =
        ∫ x in s..t, (Icc s t ∩ E).indicator r x by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hst]
      exact fun x hx => by simp [Set.indicator,hx]]
    apply le_trans _ hk
    apply intervalIntegral.integral_mono_on hst hi hr.abs
    intro x _
    by_cases h : x ∈ Icc s t ∩ E
    · rw [indicator_of_mem h]
      exact le_abs_self _
    · rw [indicator_of_notMem h]
      exact abs_nonneg _
  apply max_le _ (mul_nonneg (exp_pos _).le (le_max_right _ _))
  exact (balance_comparison hst ha hr hd).trans
    ((mul_le_mul_of_nonneg_left (le_max_left _ (0:ℝ)) (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hbound) (le_max_right _ _)))

theorem positive_balance_lower (hst : s ≤ t) (ha : AbsolutelyContinuousOnInterval m s t)
    (hr : IntervalIntegrable r volume s t) (hk : (∫ x in s..t, |r x|) ≤ D)
    (hd : ∀ᵐ x ∂volume.restrict (Icc s t), r x * max (m x) 0 ≤ deriv m x) :
    exp (-D) * max (m s) 0 ≤ max (m t) 0 := by
  rcases le_total (m s) 0 with h|h
  · rw [max_eq_right h,mul_zero]
    exact le_max_right _ _
  have hx := (intervalIntegral.abs_integral_le_integral_abs (f := r) hst).trans hk
  rw [max_eq_left h]
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (abs_le.mp hx).1) h).trans
    (((balance_lower hst ha hr h hd t (right_mem_Icc.mpr hst)).1).trans (le_max_left _ _))

end Glass
