import Paper.Sections.Bootstrap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! §8, (8.4). Total mass bounds with an integrable nonnegative birth
rate. An ordinary label may start at zero. The mass is absolutely continuous,
so the equation is only required away from a null set of times. -/
open Set MeasureTheory Real
namespace Glass

variable {m R B : ℝ → ℝ} {u s K : ℝ}

theorem birth_factor_between (hs : u ≤ s) (hm : AbsolutelyContinuousOnInterval m u s)
    (h₀ : 0 ≤ m u) (hr : IntervalIntegrable R volume u s)
    (hb : IntervalIntegrable B volume u s)
    (hn : ∀ᵐ t ∂volume.restrict (Icc u s), 0 ≤ B t)
    (he : ∀ᵐ t ∂volume.restrict (Icc u s), deriv m t = R t*m t+B t)
    (hk : (∫ t in u..s, |R t|) ≤ K) :
    exp (-K)*(m u + ∫ t in u..s, B t) ≤ m s ∧
      m s ≤ exp K*(m u + ∫ t in u..s, B t) := by
  have hv := mass_variation (b := B) hm hr (by
    rw [uIcc_of_le hs]
    exact (ae_restrict_iff' measurableSet_Icc).mp he)
  have hf : ∀ t ∈ Icc u s, exp (∫ y in t..s, R y) ∈ Icc (exp (-K)) (exp K) := by
    simpa only [mul_one] using birth_factors (C := K) (V := 1) hr (by simpa using hk)
  have h₁ := hf u (left_mem_Icc.mpr hs)
  have hc : ContinuousOn (fun t => exp (∫ y in t..s, R y)) (uIcc u s) := by
    have ha := hr.absolutelyContinuousOnInterval_intervalIntegral (c := s) right_mem_uIcc
    apply continuous_exp.comp_continuousOn
    exact ha.continuousOn.neg.congr (fun t _ => intervalIntegral.integral_symm _ _)
  have hi := hb.continuousOn_mul hc
  rw [hv,mul_add,mul_add (exp K)]
  constructor
  · refine add_le_add (mul_le_mul_of_nonneg_right h₁.1 h₀) ?_
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_ae_restrict hs (hb.const_mul _) hi
    filter_upwards [hn,ae_restrict_mem measurableSet_Icc] with t ht ht'
    exact mul_le_mul_of_nonneg_right (hf t ht').1 ht
  · refine add_le_add (mul_le_mul_of_nonneg_right h₁.2 h₀) ?_
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_ae_restrict hs hi (hb.const_mul _)
    filter_upwards [hn,ae_restrict_mem measurableSet_Icc] with t ht ht'
    exact mul_le_mul_of_nonneg_right (hf t ht').2 ht

theorem birth_factor (hs : 0 ≤ s) (hm : AbsolutelyContinuousOnInterval m 0 s)
    (h₀ : 0 ≤ m 0) (hr : IntervalIntegrable R volume 0 s)
    (hb : IntervalIntegrable B volume 0 s)
    (hn : ∀ᵐ t ∂volume.restrict (Icc 0 s), 0 ≤ B t)
    (he : ∀ᵐ t ∂volume.restrict (Icc 0 s), deriv m t = R t*m t+B t)
    (hk : (∫ t in (0:ℝ)..s, |R t|) ≤ K) :
    exp (-K)*(m 0 + ∫ t in (0:ℝ)..s, B t) ≤ m s ∧
      m s ≤ exp K*(m 0 + ∫ t in (0:ℝ)..s, B t) :=
  birth_factor_between hs hm h₀ hr hb hn he hk

theorem birth_factor_continuous (hs : 0 ≤ s) (hm : ContinuousOn m (Icc 0 s))
    (h₀ : 0 ≤ m 0) (hr : ContinuousOn R (Icc 0 s)) (hb : ContinuousOn B (Icc 0 s))
    (hn : ∀ t ∈ Ioo 0 s, 0 ≤ B t)
    (he : ∀ t ∈ Ioo 0 s, HasDerivAt m (R t*m t+B t) t)
    (hk : (∫ t in (0:ℝ)..s, |R t|) ≤ K) :
    exp (-K)*(m 0 + ∫ t in (0:ℝ)..s, B t) ≤ m s ∧
      m s ≤ exp K*(m 0 + ∫ t in (0:ℝ)..s, B t) := by
  have hd : ContinuousOn (fun t => R t*m t+B t) (Icc 0 s) := (hr.mul hm).add hb
  have hac : AbsolutelyContinuousOnInterval m 0 s := by
    have hi := hd.intervalIntegrable_of_Icc (μ := volume) hs
    have hp := hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hconst : AbsolutelyContinuousOnInterval (fun _ => m 0) 0 s :=
      (LipschitzWith.const (m 0)).lipschitzOnWith.absolutelyContinuousOnInterval
    apply (hp.add hconst).congr
    rw [uIcc_of_le hs]
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 s := Icc_subset_Icc_right ht.2
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hm.mono hsub)
      (fun x hx => he x ⟨hx.1,hx.2.trans_le ht.2⟩)
      ((hd.mono hsub).intervalIntegrable_of_Icc ht.1)
    exact eq_sub_iff_add_eq.mp h
  refine birth_factor hs hac h₀ (hr.intervalIntegrable_of_Icc hs)
    (hb.intervalIntegrable_of_Icc hs) ?_ ?_ hk
  · rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_of_forall_mem measurableSet_Ioo hn
  · rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht => (he t ht).deriv)

end Glass
