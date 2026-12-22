import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! §§7–8. A fixed initial maximal gap gives a weight with a transition
window of length √ω. Bounds are uniform in the gap and in positive ω. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff
namespace Glass

structure IsCutProfile (H₀ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ H₀
  left : ∀ x, x ≤ 0 → H₀ x = 0
  right : ∀ x, 1 ≤ x → H₀ x = 1
  interior : ∀ x, 0 < x → x < 1 → 0 < H₀ x ∧ H₀ x < 1

theorem smoothTransition_cut : IsCutProfile smoothTransition :=
  ⟨smoothTransition.contDiff, fun _ => smoothTransition.zero_of_nonpos,
    fun _ => smoothTransition.one_of_one_le, fun _ a b =>
      ⟨smoothTransition.pos_of_pos a,smoothTransition.lt_one_of_lt_one b⟩⟩

def cutWeight (H₀ : ℝ → ℝ) (w gap t : ℝ) := H₀ ((w^4-gap)/w^5 - t/√w)

variable {H₀ : ℝ → ℝ} {w gap t : ℝ}

theorem IsCutProfile.range (h : IsCutProfile H₀) (x : ℝ) : H₀ x ∈ Icc (0:ℝ) 1 := by
  rcases le_or_gt x 0 with hx|hx
  · rw [h.left x hx]
    exact ⟨le_rfl,zero_le_one⟩
  rcases le_or_gt 1 x with hy|hy
  · rw [h.right x hy]
    exact ⟨zero_le_one,le_rfl⟩
  exact Ioo_subset_Icc_self (h.interior x hx hy)

theorem cutWeight_smooth (h : IsCutProfile H₀) (w gap : ℝ) :
    ContDiff ℝ ∞ (cutWeight H₀ w gap) :=
  h.smooth.comp (contDiff_const.sub (contDiff_id.div_const _))

theorem cutWeight_antitone (h : Monotone H₀) (w gap : ℝ) :
    Antitone (cutWeight H₀ w gap) :=
  fun _ _ hxy => h (sub_le_sub_left (div_le_div_of_nonneg_right hxy (sqrt_nonneg w)) _)

theorem cutWeight_range (h : IsCutProfile H₀) (w gap t : ℝ) :
    cutWeight H₀ w gap t ∈ Icc (0:ℝ) 1 := h.range _

theorem cutWeight_pos (h : IsCutProfile H₀) (hw : 0 < w) (gap t : ℝ) :
    0 < cutWeight H₀ w gap t ↔ gap < w^4 * (1-t*√w) := by
  have hh (x : ℝ) : 0 < H₀ x ↔ 0 < x := by
    constructor
    · intro hp
      by_contra! hn
      exact hp.ne' (h.left x hn)
    · intro hx
      rcases lt_or_ge x 1 with hy|hy
      · exact (h.interior x hx hy).1
      · rw [h.right x hy]
        exact one_pos
  have hr := sqrt_pos.mpr hw
  have he : t / √w * w^5 = w^4 * t * √w := by
    field_simp
    rw [sq_sqrt hw.le]
  rw [cutWeight,hh,sub_pos,lt_div_iff₀ (by positivity : 0 < w^5),he]
  constructor <;> intro hh' <;> linarith

theorem cutWeight_separated (h : IsCutProfile H₀) (hw : 0 < w)
    (hs : w^4 * (1-t*√w) ≤ gap) :
    cutWeight H₀ w gap t = 0 ∧ deriv (cutWeight H₀ w gap) t = 0 := by
  have h0 := le_antisymm (not_lt.mp (mt (cutWeight_pos h hw gap t).mp (not_lt.mpr hs)))
    (cutWeight_range h w gap t).1
  have hm : IsLocalMin (cutWeight H₀ w gap) t :=
    Eventually.of_forall fun x => h0.trans_le (cutWeight_range h w gap x).1
  exact ⟨h0,hm.deriv_eq_zero⟩

theorem cutWeight_deriv (h : IsCutProfile H₀) (w gap t : ℝ) :
    deriv (cutWeight H₀ w gap) t =
      -deriv H₀ ((w^4-gap)/w^5 - t/√w) / √w := by
  have hd := ((hasDerivAt_id' t).div_const (√w)).const_sub ((w^4-gap)/w^5)
  have he := ((h.smooth.differentiable (by simp) _).hasDerivAt.comp t hd).deriv
  unfold cutWeight
  simpa only [Function.comp_def,div_eq_mul_inv,one_mul,mul_neg,neg_mul] using he

private theorem cut_integral {a d C : ℝ} (hd : 0 < d) {f : ℝ → ℝ} (hm : Measurable f)
    (hf : ∀ t, 0 ≤ f t ∧ f t ≤ C) (hs : ∀ t, t ∉ Ioo (a-d) a → f t = 0) :
    Integrable f ∧ (∫ t, f t) ≤ d*C := by
  have hi : IntegrableOn f (Ioo (a-d) a) := by
    apply (integrable_const C).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (hf t).1]; exact (hf t).2
  refine ⟨(integrableOn_iff_integrable_of_support_subset
    (show Function.support f ⊆ Ioo (a-d) a from fun t ht => by
      by_contra h
      exact ht (hs t h))).mp hi,?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  have hc : IntegrableOn (fun _ : ℝ => C) (Ioo (a-d) a) := integrable_const _
  apply (setIntegral_mono_on hi hc measurableSet_Ioo (fun t _ => (hf t).2)).trans
  rw [setIntegral_const,measureReal_def,Real.volume_Ioo,sub_sub_cancel,
    ENNReal.toReal_ofReal hd.le,smul_eq_mul]

/-- Both integrands vanish off this open interval, including its endpoints. -/
theorem cutWeight_window (h : IsCutProfile H₀) (hw : 0 < w) (gap t : ℝ)
    (hs : t ∉ Ioo (((w^4-gap)/w^5)*√w-√w) (((w^4-gap)/w^5)*√w)) :
    deriv (cutWeight H₀ w gap) t = 0 ∧
      (if 0 < cutWeight H₀ w gap t then |cutWeight H₀ w gap t - 1| else 0) = 0 := by
  let a := (w^4-gap)/w^5
  have hr := sqrt_pos.mpr hw
  change t ∉ Ioo (a*√w-√w) (a*√w) at hs
  rcases le_or_gt (a*√w) t with ht|ht
  · have hz : cutWeight H₀ w gap t = 0 :=
      h.left _ (sub_nonpos.mpr ((le_div_iff₀ hr).mpr ht))
    have hm : IsLocalMin (cutWeight H₀ w gap) t :=
      Eventually.of_forall fun x => hz.trans_le (cutWeight_range h w gap x).1
    exact ⟨hm.deriv_eq_zero,by simp [hz]⟩
  · have hu : t ≤ a*√w-√w := le_of_not_gt (fun h' => hs ⟨h',ht⟩)
    have h' : t/√w ≤ a-1 := (div_le_iff₀ hr).mpr (by linarith)
    have hz : cutWeight H₀ w gap t = 1 := h.right _ (show 1 ≤ a-t/√w by linarith)
    have hm : IsLocalMax (cutWeight H₀ w gap) t :=
      Eventually.of_forall fun x => (cutWeight_range h w gap x).2.trans_eq hz.symm
    exact ⟨hm.deriv_eq_zero,by simp [hz]⟩

theorem cutWeight_bounds (h : IsCutProfile H₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ w : ℝ, 0 < w → ∀ gap : ℝ,
      (∀ t, |deriv (cutWeight H₀ w gap) t| ≤ K / √w) ∧
      Integrable (fun t => |deriv (cutWeight H₀ w gap) t|) ∧
      (∫ t, |deriv (cutWeight H₀ w gap) t|) ≤ K := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (h.smooth.continuous_deriv (by simp)).continuousOn
  let K := max 1 C
  have hk : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hb (x : ℝ) : |deriv H₀ x| ≤ K := by
    rcases le_or_gt x 0 with hx|hx
    · have hm : IsLocalMin H₀ x :=
        Eventually.of_forall fun y => (h.left x hx).trans_le (h.range y).1
      rw [hm.deriv_eq_zero,abs_zero]
      exact hk.le
    rcases le_or_gt 1 x with hy|hy
    · have hm : IsLocalMax H₀ x :=
        Eventually.of_forall fun y => (h.range y).2.trans_eq (h.right x hy).symm
      rw [hm.deriv_eq_zero,abs_zero]
      exact hk.le
    exact (hC x ⟨hx.le,hy.le⟩).trans (le_max_right _ _)
  refine ⟨K,hk,?_⟩
  intro w hw gap
  have hr := sqrt_pos.mpr hw
  have hd (t : ℝ) : |deriv (cutWeight H₀ w gap) t| ≤ K / √w := by
    rw [cutWeight_deriv h,abs_div,abs_neg,abs_of_pos hr]
    exact div_le_div_of_nonneg_right (hb _) hr.le
  have hm := ((cutWeight_smooth h w gap).continuous_deriv (by simp)).abs.measurable
  obtain ⟨hi,he⟩ := cut_integral hr hm (fun t => ⟨abs_nonneg _,hd t⟩)
    (fun t ht => by rw [(cutWeight_window h hw gap t ht).1,abs_zero])
  rw [mul_div_cancel₀ _ hr.ne'] at he
  exact ⟨hd,hi,he⟩

theorem cutWeight_deficit (h : IsCutProfile H₀) (hw : 0 < w) (gap : ℝ) :
    Integrable (fun t => if 0 < cutWeight H₀ w gap t then |cutWeight H₀ w gap t - 1| else 0) ∧
    (∫ t, if 0 < cutWeight H₀ w gap t then |cutWeight H₀ w gap t - 1| else 0) ≤ √w := by
  have hφ := (cutWeight_smooth h w gap).continuous
  have hm : Measurable (fun t => if 0 < cutWeight H₀ w gap t then
      |cutWeight H₀ w gap t - 1| else 0) :=
    Measurable.ite (measurableSet_lt measurable_const hφ.measurable)
      (hφ.sub continuous_const).abs.measurable measurable_const
  rw [← mul_one (√w)]
  refine cut_integral (sqrt_pos.mpr hw) hm ?_ (fun t ht => (cutWeight_window h hw gap t ht).2)
  intro t
  have ht := cutWeight_range h w gap t
  split
  · exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  · exact ⟨le_rfl,zero_le_one⟩

end Glass
