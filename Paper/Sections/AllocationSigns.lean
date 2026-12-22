import Paper.Sections.Compensator
import Paper.Sections.Bootstrap

/-! §§7–8. An uncharged balance has losses proportional to its positive
part. It stays nonnegative, including when it starts at zero at a launch. -/
open Set Real MeasureTheory
namespace Glass

variable {s H : ℝ} {m r : ℝ → ℝ}

/-- On the region where the balance is positive, keep the given rate.
Elsewhere use zero, so that the linear comparison applies before the sign
of the balance has been established. -/
theorem balance_nonneg (hs : s ≤ H) (hm : AbsolutelyContinuousOnInterval m s H)
    (hr : IntervalIntegrable r volume s H) (h₀ : 0 ≤ m s)
    (hd : ∀ᵐ x ∂volume.restrict (Icc s H), r x * max (m x) 0 ≤ deriv m x) :
    0 ≤ m H := by
  let E := Icc s H ∩ m ⁻¹' Ioi 0
  have hE : MeasurableSet E := by
    have hc := hm.continuousOn
    rw [uIcc_of_le hs] at hc
    have ht := (hc.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Iic (a := (0:ℝ)))).measurableSet
    rw [show E = Icc s H \ (Icc s H ∩ m ⁻¹' Iic 0) by ext x; simp [E]]
    exact measurableSet_Icc.diff ht
  have hi : IntervalIntegrable (E.indicator r) volume s H :=
    ⟨hr.1.indicator hE,hr.2.indicator hE⟩
  have hb : ∀ᵐ x : ℝ, x ∈ Icc s H → E.indicator r x * m x ≤ deriv m x := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd] with x hx hmem
    apply le_trans _ (hx hmem)
    by_cases hp : 0 < m x
    · rw [indicator_of_mem (show x ∈ E from ⟨hmem,hp⟩), max_eq_left hp.le]
    · rw [indicator_of_notMem (show x ∉ E from fun he => hp he.2),
        max_eq_right (not_lt.mp hp),zero_mul,mul_zero]
  exact (mul_nonneg (exp_pos _).le h₀).trans
    (principal_mass_lower (C := ∫ x in s..H, |E.indicator r x|) (V := 1)
      hs hm h₀ hi (by rw [mul_one]) hb)

/-- The exact integrating factor is valid on every prefix, without a
smallness or sign restriction on the integrable rate. -/
theorem balance_lower (hs : s ≤ H) (hm : AbsolutelyContinuousOnInterval m s H)
    (hr : IntervalIntegrable r volume s H) (h₀ : 0 ≤ m s)
    (hd : ∀ᵐ x ∂volume.restrict (Icc s H), r x * max (m x) 0 ≤ deriv m x) :
    ∀ t ∈ Icc s H, exp (∫ x in s..t, r x) * m s ≤ m t ∧ max (m t) 0 = m t := by
  have sub (t : ℝ) (ht : t ∈ Icc s H) : uIcc s t ⊆ uIcc s H := by
    rw [uIcc_of_le ht.1,uIcc_of_le hs]
    exact Icc_subset_Icc_right ht.2
  have hp (t : ℝ) (ht : t ∈ Icc s H) : max (m t) 0 = m t := by
    apply max_eq_left
    exact balance_nonneg ht.1 (hm.mono (sub t ht)) (hr.mono_set (sub t ht)) h₀
      (hd.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)))
  intro t ht
  refine ⟨?_,hp t ht⟩
  let b := fun x => deriv m x - r x * m x
  have hv := mass_variation (b := b) (hm.mono (sub t ht)) (hr.mono_set (sub t ht))
    (Filter.Eventually.of_forall fun x _ => by dsimp [b]; ring)
  apply le_trans _ hv.ge
  apply le_add_of_nonneg_right
  apply intervalIntegral.integral_nonneg_of_ae_restrict ht.1
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd] with x hx hxt
  have hx' : x ∈ Icc s H := Icc_subset_Icc_right ht.2 hxt
  exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (by simpa only [hp x hx'] using hx hx'))

theorem balance_lower_half (hs : s ≤ H) (hm : AbsolutelyContinuousOnInterval m s H)
    (hr : IntervalIntegrable r volume s H) (h₀ : 0 ≤ m s)
    (hd : ∀ᵐ x ∂volume.restrict (Icc s H), r x * max (m x) 0 ≤ deriv m x)
    (hb : (∫ x in s..H, |r x|) ≤ log 2) :
    ∀ t ∈ Icc s H, m s / 2 ≤ m t := by
  intro t ht
  have hi : |∫ x in s..t, r x| ≤ log 2 :=
    (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
      ((intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall fun x => abs_nonneg (r x)) hr.abs).trans hb)
  have he := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (abs_le.mp hi).1) h₀
  rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 2),inv_mul_eq_div] at he
  exact he.trans (balance_lower hs hm hr h₀ hd t ht).1

end Glass
