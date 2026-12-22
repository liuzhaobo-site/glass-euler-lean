import Paper.Sections.FrontIntegral
import Paper.Sections.Compact
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Spatial budget, strong time continuity and traces of a single moving front. -/

open Set MeasureTheory Filter
open scoped ENNReal
namespace Glass

private theorem step_near {L a ρ : ℝ} {u v p : State}
    (hr : max ‖u-p‖ ‖v-p‖ + ‖u-v‖ ≤ ρ) :
    Near L p ρ (fun x => if x < a then u else v) := by
  let F : Profile := fun x => if x < a then u else v
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have hi : Integrable F (dx L) :=
    Integrable.piecewise (s := Iio a) measurableSet_Iio.nullMeasurableSet
      (integrable_const u).integrableOn (integrable_const v).integrableOn
  have he : eLpNorm (fun x => F x - p) ∞ (dx L) ≤ ENNReal.ofReal (max ‖u-p‖ ‖v-p‖) := by
    have hm : AEStronglyMeasurable (fun x => F x - p) (dx L) :=
      hi.aestronglyMeasurable.sub aestronglyMeasurable_const
    rw [eLpNorm_exponent_top hm]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards with x
    unfold F
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  let φ (x : ℝ) : ℕ := if x < a then 0 else 1
  let g (n : ℕ) : State := if n = 0 then u else v
  have hm : MonotoneOn φ (Ioo 0 L) := by
    intro x _ y _ hxy
    unfold φ
    split_ifs with hx hy hy
    · exact le_rfl
    · exact zero_le_one
    · exact (hx (hxy.trans_lt hy)).elim
    · exact le_rfl
  have hs : MapsTo φ (Ioo 0 L) {0, 1} := by
    intro x _
    unfold φ
    split <;> simp
  have ht : tv L F ≤ ENNReal.ofReal ‖u-v‖ := by
    refine (iInf_le (fun t : {t : Profile // SliceEq L F t} =>
      eVariationOn t.val (Ioo 0 L)) ⟨F, EventuallyEq.rfl⟩).trans ?_
    change eVariationOn F (Ioo 0 L) ≤ _
    have hF : F = g ∘ φ := by
      funext x
      simp only [F,g,Function.comp_apply,φ]
      split <;> simp
    rw [hF]
    refine (eVariationOn.comp_le_of_monotoneOn g φ hm hs).trans ?_
    rw [eVariationOn.pair]
    change edist u v ≤ _
    rw [edist_dist,dist_eq_norm]
  refine ⟨hi,(add_le_add he ht).trans ?_⟩
  rw [← ENNReal.ofReal_add ((norm_nonneg _).trans (le_max_left _ _)) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hr

/-- When the step moves from a to b, the changed part is precisely
the half-open interval [a,b) intersected with the material interval. -/
private theorem step_l1 {L a b : ℝ} (u v : State) (hab : a ≤ b) :
    l1 L (fun x => if x < b then u else v) (fun x => if x < a then u else v) ≤
      (b-a) * ‖u-v‖ := by
  have he : (fun x => ‖(if x < b then u else v) - (if x < a then u else v)‖) =
      (Ico a b).indicator (fun _ => ‖u-v‖) := by
    funext x
    by_cases hx : x < a
    · simp [hx,hx.trans_le hab]
    by_cases hy : x < b
    · rw [ite_eq_left hy, ite_eq_right hx,
        indicator_of_mem (show x ∈ Ico a b from ⟨le_of_not_gt hx,hy⟩)]
    · simp [hx,hy]
  unfold l1
  rw [he, integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← Real.volume_real_Ico_of_le hab, measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    (Measure.restrict_le_self _)

theorem front_lip (L T s a : ℝ) (u v : State) :
    LipBound L T (|s| * ‖u-v‖) (frontPath s a u v) := by
  intro t _ r _
  have he : |s| * ‖u-v‖ * |r-t| = |(a+s*r) - (a+s*t)| * ‖u-v‖ := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
    ring
  rw [he]
  rcases le_total (a+s*t) (a+s*r) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact step_l1 u v h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    have hsym : l1 L (frontPath s a u v r) (frontPath s a u v t) =
        l1 L (frontPath s a u v t) (frontPath s a u v r) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => norm_sub_rev _ _
    rw [hsym]
    exact step_l1 u v h

theorem front_budget {L T s ρ : ℝ} {u v p : State} (_hL : 0 < L) (_hs : 0 < s)
    (hr : max ‖u-p‖ ‖v-p‖ + ‖u-v‖ ≤ ρ) :
    Budget L T p ρ (frontPath s 0 u v) := by
  have hn (t : ℝ) : Near L p ρ (frontPath s 0 u v t) := step_near hr
  exact ⟨lip_continuous (fun t _ => (hn t).1) (front_lip L T s 0 u v), fun t _ => hn t⟩

theorem front_ends {L s : ℝ} (hs : 0 < s) (u v : State) :
    SliceEq L (frontPath s 0 u v 0) (const v) ∧
      SliceEq L (frontPath s 0 u v (L/s)) (const u) := by
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [frontPath,mul_zero,zero_add,ite_eq_right (not_lt.mpr hx.1.le),const]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [frontPath,mul_div_cancel₀ _ hs.ne',zero_add,ite_eq_left hx.2,const]

end Glass
