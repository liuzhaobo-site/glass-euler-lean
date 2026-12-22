import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith

/-! §8.2, Lemma 8.1: a nonnegative probability shape translated along one
family has bounded time integral along every transverse curve. -/
noncomputable section
namespace Glass
open MeasureTheory Set Filter
open scoped NNReal

variable {H g : ℝ} {F φ X Y : ℝ → ℝ}

/-- Comparison with the probability mass swept out by F. Only continuity
and the lower secant bound are needed; no pointwise velocity is assumed. -/
theorem transverse_position (hH : 0 ≤ H) (hg : 0 < g)
    (hF : ContinuousOn F (Icc 0 H))
    (hgap : ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, s ≤ t → g*(t-s) ≤ F t - F s)
    (hc : Continuous φ) (hn : ∀ x, 0 ≤ φ x) :
    g * (∫ t in Icc 0 H, φ (F t)) ≤ ∫ x in Icc (F 0) (F H), φ x := by
  have hm : MonotoneOn F (Icc 0 H) := by
    intro s hs t ht hst
    exact sub_nonneg.mp ((mul_nonneg hg.le (sub_nonneg.mpr hst)).trans (hgap s hs t ht hst))
  have hm' : MonotoneOn (fun t => F t - g*t) (Icc 0 H) := by
    intro s hs t ht hst
    linarith only [hgap s hs t ht hst]
  have hends := hm (left_mem_Icc.mpr hH) (right_mem_Icc.mpr hH) hH
  let A : ℝ → ℝ := fun x => ∫ u in (F 0)..x, φ u
  have hA : Monotone A := by
    intro s t hst
    have had := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (F 0) s) (hc.intervalIntegrable s t)
    change (∫ u in (F 0)..s, φ u) ≤ ∫ u in (F 0)..t, φ u
    rw [← had]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall hst hn)
  have hAF : MonotoneOn (A ∘ F) (uIcc 0 H) := by
    rw [uIcc_of_le hH]
    exact fun _ hs _ ht hst => hA (hm hs ht hst)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have hBV : BoundedVariationOn F (uIcc 0 H) := by
    rw [uIcc_of_le hH]
    exact hm.boundedVariationOn (C := B) (fun x hx => by simpa using hB x hx)
  have hineq : (fun t => g * φ (F t)) ≤ᵐ[volume.restrict (Icc 0 H)] deriv (A ∘ F) := by
    rw [EventuallyLE, ← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hBV.ae_differentiableAt_of_mem_uIcc] with t ht ht'
    rw [uIcc_of_le hH] at ht
    have hd := (ht (Ioo_subset_Icc_self ht')).hasDerivAt
    have hder : 0 ≤ deriv (fun t => F t - g*t) t := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht'.1 ht'.2)]
      exact hm'.derivWithin_nonneg
    change 0 ≤ deriv (F - (fun x => g*x)) t at hder
    rw [(hd.sub (hasDerivAt_const_mul g)).deriv] at hder
    have hdA : HasDerivAt A (φ (F t)) (F t) := (hc.integral_hasStrictDerivAt _ _).hasDerivAt
    rw [(hdA.comp t hd).deriv, mul_comm]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hder) (hn _)
  have hi : IntegrableOn (fun t => g * φ (F t)) (Icc 0 H) volume :=
    (continuousOn_const.mul (hc.comp_continuousOn hF)).integrableOn_Icc
  have hj := (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mp hAF.intervalIntegrable_deriv
  have hle := integral_mono_ae hi hj hineq
  have hupper := hAF.intervalIntegral_deriv_mem_uIcc
  have hpos : 0 ≤ (A ∘ F) H - (A ∘ F) 0 := sub_nonneg.mpr (hA hends)
  rw [uIcc_of_le hpos] at hupper
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc (f := deriv (A ∘ F)),
    ← intervalIntegral.integral_of_le hH] at hle
  refine (hle.trans hupper.2).trans_eq ?_
  simp only [Function.comp_apply, A, intervalIntegral.integral_same, sub_zero,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hends]

/-- Transverse probability estimate in the increasing orientation. -/
theorem transverse (hH : 0 ≤ H) (hg : 0 < g)
    (hY : ContinuousOn Y (Icc 0 H)) (hX : ContinuousOn X (Icc 0 H))
    (hgap : ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, s ≤ t →
      g*(t-s) ≤ (Y t-X t) - (Y s-X s))
    (hc : Continuous φ) (hn : ∀ x, 0 ≤ φ x) (hprob : (∫ x, φ x) = 1) :
    (∫ t in Icc 0 H, φ (Y t - X t)) ≤ 1/g := by
  rw [le_div_iff₀ hg, mul_comm]
  exact (transverse_position hH hg (hY.sub hX) hgap hc hn).trans
    ((setIntegral_le_integral (integrable_of_integral_eq_one hprob)
      (Eventually.of_forall hn)).trans_eq hprob)


/-- Uniform separation in either order. The order is fixed on the entire
time interval and cannot be chosen separately at each pair of times. -/
def TransverseGap (H g : ℝ) (Y X : ℝ → ℝ) : Prop :=
  (∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, s ≤ t → g*(t-s) ≤ (Y t-X t) - (Y s-X s)) ∨
  (∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, s ≤ t → g*(t-s) ≤ (X t-Y t) - (X s-Y s))

theorem transverse_translate (hH : 0 ≤ H) (hg : 0 < g)
    (hY : ContinuousOn Y (Icc 0 H)) (hX : ContinuousOn X (Icc 0 H))
    (hgap : TransverseGap H g Y X)
    (hc : Continuous φ) (hn : ∀ x, 0 ≤ φ x) (hprob : (∫ x, φ x) = 1) (z : ℝ) :
    (∫ t in Icc 0 H, φ (Y t + z - X t)) ≤ 1/g := by
  have hy : ContinuousOn (fun t => Y t + z) (Icc 0 H) := hY.add continuousOn_const
  rcases hgap with h | h
  · refine transverse hH hg hy hX ?_ hc hn hprob
    intro s hs t ht hst
    linarith only [h s hs t ht hst]
  · have hrev : ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, s ≤ t →
        g*(t-s) ≤ (X t-(Y t+z)) - (X s-(Y s+z)) := by
      intro s hs t ht hst
      linarith only [h s hs t ht hst]
    have hφ : Continuous (fun x => φ (-x)) := hc.comp continuous_neg
    have hmass := (integral_neg_eq_self φ volume).trans hprob
    simpa only [neg_sub] using
      (transverse hH hg hX hy hrev hφ (fun x => hn (-x)) hmass)

theorem transverse_lipschitz {K L : ℝ≥0} (hH : 0 ≤ H) (hg : 0 < g)
    (hY : LipschitzOnWith K Y (Icc 0 H)) (hX : LipschitzOnWith L X (Icc 0 H))
    (hgap : TransverseGap H g Y X)
    (hc : Continuous φ) (hn : ∀ x, 0 ≤ φ x) (hprob : (∫ x, φ x) = 1) :
    (∫ t in Icc 0 H, φ (Y t - X t)) ≤ 1/g := by
  simpa only [add_zero] using transverse_translate hH hg hY.continuousOn
    hX.continuousOn hgap hc hn hprob 0

/-- Apply the geometric bound label by label, with a separate probability
shape and mass majorant for each label. This is the summation in (8.3). -/
theorem transverse_family {ι : Type*} [Fintype ι]
    {X m φ : ι → ℝ → ℝ} {M : ι → ℝ} (hH : 0 ≤ H) (hg : 0 < g)
    (hY : ContinuousOn Y (Icc 0 H))
    (hX : ∀ i, ContinuousOn (X i) (Icc 0 H))
    (hgap : ∀ i, TransverseGap H g Y (X i))
    (hc : ∀ i, Continuous (φ i)) (hn : ∀ i x, 0 ≤ φ i x)
    (hprob : ∀ i, (∫ x, φ i x) = 1)
    (hm : ∀ i, ContinuousOn (m i) (Icc 0 H))
    (hM : ∀ i, 0 ≤ M i) (hbound : ∀ i, ∀ t ∈ Icc 0 H, m i t ≤ M i)
    (z : ℝ) :
    (∫ t in Icc 0 H, ∑ i, m i t * φ i (Y t + z - X i t)) ≤ (∑ i, M i)/g := by
  have hi (i : ι) : ContinuousOn (fun t => φ i (Y t + z - X i t)) (Icc 0 H) :=
    (hc i).comp_continuousOn ((hY.add continuousOn_const).sub (hX i))
  have hint (i : ι) :
      IntegrableOn (fun t => m i t * φ i (Y t + z - X i t)) (Icc 0 H) volume :=
    ((hm i).mul (hi i)).integrableOn_Icc
  rw [integral_finsetSum _ (fun i _ => hint i), Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hconst : IntegrableOn (fun t => M i * φ i (Y t + z - X i t)) (Icc 0 H) volume :=
    (continuousOn_const.mul (hi i)).integrableOn_Icc
  refine (setIntegral_mono_on (hint i) hconst measurableSet_Icc
    (fun t ht => mul_le_mul_of_nonneg_right (hbound i t ht) (hn i _))).trans ?_
  rw [integral_const_mul]
  simpa only [← mul_div_assoc, mul_one] using
    mul_le_mul_of_nonneg_left
      (transverse_translate hH hg hY (hX i) (hgap i) (hc i) (hn i) (hprob i) z) (hM i)


/-- With the trial bootstrap bound ∑ Mᵢ ≤ 2 V this gives (8.3),
including the translates required in the proof of (8.2). -/
theorem transverse_bootstrap {ι : Type*} [Fintype ι]
    {X m φ : ι → ℝ → ℝ} {M : ι → ℝ} {V : ℝ} (hH : 0 ≤ H) (hg : 0 < g)
    (hY : ContinuousOn Y (Icc 0 H))
    (hX : ∀ i, ContinuousOn (X i) (Icc 0 H))
    (hgap : ∀ i, TransverseGap H g Y (X i))
    (hc : ∀ i, Continuous (φ i)) (hn : ∀ i x, 0 ≤ φ i x)
    (hprob : ∀ i, (∫ x, φ i x) = 1)
    (hm : ∀ i, ContinuousOn (m i) (Icc 0 H))
    (hM : ∀ i, 0 ≤ M i) (hbound : ∀ i, ∀ t ∈ Icc 0 H, m i t ≤ M i)
    (hV : ∑ i, M i ≤ 2 * V) (z : ℝ) :
    (∫ t in Icc 0 H, ∑ i, m i t * φ i (Y t + z - X i t)) ≤ (2/g)*V := by
  refine (transverse_family hH hg hY hX hgap hc hn hprob hm hM hbound z).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hV hg.le

end Glass

