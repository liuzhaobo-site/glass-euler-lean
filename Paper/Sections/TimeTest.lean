import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open Set Filter MeasureTheory Real
open scoped ContDiff Topology

namespace Glass
noncomputable section

/-- A smooth nondecreasing transition on [a, a + d], used with d > 0. -/
private def ramp (a d t : ℝ) := smoothTransition ((t - a) / d)

private theorem ramp_smooth (a d : ℝ) : ContDiff ℝ ∞ (ramp a d) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const d)

private theorem ramp_left {a d t : ℝ} (hd : 0 < d) (h : t ≤ a) : ramp a d t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le)

private theorem ramp_right {a d t : ℝ} (hd : 0 < d) (h : a + d ≤ t) : ramp a d t = 1 :=
  smoothTransition.one_of_one_le ((one_le_div hd).mpr (by linarith))

private theorem ramp_mono (a : ℝ) {d : ℝ} (hd : 0 < d) : Monotone (ramp a d) := by
  intro x y hxy
  exact smoothTransition.monotone (div_le_div_of_nonneg_right
    (sub_le_sub_right hxy a) hd.le)

private theorem ramp_deriv_left {a d t : ℝ} (hd : 0 < d) (h : t < a) :
    deriv (ramp a d) t = 0 := by
  have hc : ramp a d =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [gt_mem_nhds h] with x hx using ramp_left hd hx.le
  rw [hc.deriv_eq, deriv_const']

private theorem ramp_deriv_right {a d t : ℝ} (hd : 0 < d) (h : a + d < t) :
    deriv (ramp a d) t = 0 := by
  have hc : ramp a d =ᶠ[𝓝 t] (fun _ => 1) := by
    filter_upwards [lt_mem_nhds h] with x hx using ramp_right hd hx.le
  rw [hc.deriv_eq, deriv_const']

private theorem ramp_integral {a d T : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hb : a + d ≤ T) :
    (∫ t in Ioo 0 T, deriv (ramp a d) t) = 1 := by
  have hc := ramp_smooth a d
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : 0 ≤ T),
    intervalIntegral.integral_deriv_eq_sub' _ rfl
      (fun x _ => hc.differentiable (by simp) x) (hc.continuous_deriv (by simp)).continuousOn,
    ramp_left hd ha, ramp_right hd hb, sub_zero]

/-- A continuous function with nonnegative distributional derivative on the open
interval has ordered endpoint values. No regularity outside [0,T] is assumed. -/
theorem time_test {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (hw : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo 0 T →
      (∀ t, 0 ≤ θ t) → (∫ t in Ioo (0:ℝ) T, f t * deriv θ t) ≤ 0) :
    f 0 ≤ f T := by
  by_contra! hfT
  obtain ⟨b, hb, hb'⟩ := exists_between hfT
  obtain ⟨a, hba, ha⟩ := exists_between hb'
  obtain ⟨r, hr, h0⟩ := Metric.continuousWithinAt_iff.mp
    (hf 0 (left_mem_Icc.mpr hT.le)) (f 0 - a) (by linarith)
  obtain ⟨s, hs, h1⟩ := Metric.continuousWithinAt_iff.mp
    (hf T (right_mem_Icc.mpr hT.le)) (b - f T) (by linarith)
  obtain ⟨d, hd, hd'⟩ := exists_between (lt_min (lt_min hr hs) hT)
  let w := d / 5
  have hw' : 0 < w := by unfold w; linarith
  obtain ⟨⟨hdr,hds⟩,hdT⟩ := (and_congr_left' (lt_min_iff)).mp (lt_min_iff.mp hd')
  have hwT : 5*w < T := by unfold w; linarith
  let L := ramp w w
  let R := ramp (T-2*w) w
  have hL : ContDiff ℝ ∞ L := ramp_smooth _ _
  have hR : ContDiff ℝ ∞ R := ramp_smooth _ _
  have hsupp : Function.support (L-R) ⊆ Icc w (T-w) := by
    intro t ht
    change L t - R t ≠ 0 at ht
    constructor
    · by_contra! h
      exact ht (sub_eq_zero.mpr ((ramp_left hw' h.le).trans
        (ramp_left hw' (by linarith : t ≤ T-2*w)).symm))
    · by_contra! h
      exact ht (sub_eq_zero.mpr ((ramp_right hw' (by linarith : w+w ≤ t)).trans
        (ramp_right hw' (by linarith : T-2*w+w ≤ t)).symm))
  have hθ := hw (L-R) (hL.sub hR)
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)
    ((closure_minimal hsupp isClosed_Icc).trans (Icc_subset_Ioo hw' (by linarith)))
    (fun t => sub_nonneg.mpr (smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith : t-(T-2*w) ≤ t-w) hw'.le)))
  have hal : IntegrableOn (fun t => a * deriv L t) (Ioo 0 T) volume :=
    ((continuous_const.mul (hL.continuous_deriv (by simp))).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hbr : IntegrableOn (fun t => b * deriv R t) (Ioo 0 T) volume :=
    ((continuous_const.mul (hR.continuous_deriv (by simp))).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hint : IntegrableOn (fun t => f t * deriv (L-R) t) (Ioo 0 T) volume :=
    (hf.mul ((hL.sub hR).continuous_deriv (by simp)).continuousOn).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hle : (∫ t in Ioo 0 T, a * deriv L t - b * deriv R t) ≤ 0 := by
    refine le_trans (setIntegral_mono_on (hal.sub hbr) hint measurableSet_Ioo ?_) hθ
    intro t ht
    change a * deriv L t - b * deriv R t ≤ f t * deriv (L-R) t
    rw [deriv_sub (hL.differentiable (by simp) t) (hR.differentiable (by simp) t), mul_sub]
    apply sub_le_sub
    · by_cases h : t ≤ w+w
      · have hnear := h0 (Ioo_subset_Icc_self ht) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
          unfold w at h
          linarith)
        rw [Real.dist_eq, abs_lt] at hnear
        exact mul_le_mul_of_nonneg_right (by linarith) (ramp_mono w hw').deriv_nonneg
      · change a * deriv (ramp w w) t ≤ f t * deriv (ramp w w) t
        rw [ramp_deriv_right hw' (lt_of_not_ge h), mul_zero, mul_zero]
    · by_cases h : T-2*w ≤ t
      · have hnear := h1 (Ioo_subset_Icc_self ht) (by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
          unfold w at h
          linarith)
        rw [Real.dist_eq, abs_lt] at hnear
        exact mul_le_mul_of_nonneg_right (by linarith) (ramp_mono (T-2*w) hw').deriv_nonneg
      · change f t * deriv (ramp (T-2*w) w) t ≤ b * deriv (ramp (T-2*w) w) t
        rw [ramp_deriv_left hw' (lt_of_not_ge h), mul_zero, mul_zero]
  have hl : (∫ t in Ioo 0 T, deriv L t) = 1 := ramp_integral hw' hw'.le (by linarith)
  have hr' : (∫ t in Ioo 0 T, deriv R t) = 1 :=
    ramp_integral hw' (by linarith : 0 ≤ T-2*w) (by linarith)
  rw [integral_sub hal hbr, integral_const_mul, integral_const_mul, hl, hr'] at hle
  linarith

end
end Glass

