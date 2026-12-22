import VelocitySquare12
import WindowSlab12

/-! Integrate the pressure and velocity estimates in the window length.
The endpoint error contains an extra power of the averaging width. -/
noncomputable section
open MeasureTheory Set Filter Metric
namespace Glass.EntropyLocal12

variable {γ L T ρ w J : ℝ} {U : Path} {p : State}

def pDiff (γ : ℝ) (a b : State) := |pressure γ a-pressure γ b|

def vSq (a b : State) := (a 1-b 1)^2

theorem diff_window (hu : Admissible γ L T U)
    (hw : 0 < w) (hl : w < L) (hJ : 0 ≤ J)
    (hP : ∀ k, 0 < k → k < L → (∫ t, ∫ x, |P γ k U t x| ∂dx (L-k) ∂dx T) ≤ J) :
    Integrable (window w (pDiff γ) U) (slab (L-w) T) ∧
      (∫ t, ∫ x, window w (pDiff γ) U (t,x) ∂dx (L-w) ∂dx T) ≤ w*(w*J) := by
  have hm : Measurable (Function.uncurry (pDiff γ)) := by
    unfold Function.uncurry pDiff pressure
    fun_prop
  refine window_bound hu hw hm (fun _ _ => abs_nonneg _) ?_
  intro h hh
  obtain ⟨hi,hb⟩ := pressure_change hh.1 (show L-w+h ≤ L by linarith [hh.2]) hu
    (hP h hh.1 (hh.2.trans hl))
  exact ⟨hi,hb.trans (mul_le_mul_of_nonneg_right hh.2.le hJ)⟩

theorem sq_window (hg : 1 < γ) (hT : 0 < T) (hr : 0 < ρ)
    (hu : Admissible γ L T U) (hb : Budget L T p ρ U)
    (hw : 0 < w) (hl : w < L) (hJ : 0 ≤ J)
    (hP : ∀ k, 0 < k → k < L → (∫ t, ∫ x, |P γ k U t x| ∂dx (L-k) ∂dx T) ≤ J) :
    Integrable (window w vSq U) (slab (L-w) T) ∧
      (∫ t, ∫ x, window w vSq U (t,x) ∂dx (L-w) ∂dx T) ≤
        w*(2*w^2*ρ^2 + 2*w*ρ*J) := by
  have hm : Measurable (Function.uncurry vSq) := by
    unfold Function.uncurry vSq
    fun_prop
  refine window_bound hu hw hm (fun _ _ => sq_nonneg _) ?_
  intro h hh
  refine ⟨sub_slab (V_strip hh.1 hr hu hb) (sub_le_sub_left hh.2.le L),?_⟩
  have he := velocity_square hg hT hh.1 (sub_pos.mpr hl) (by linarith [hh.2]) hu hb hr hP
  exact he.trans (by have ha := hh.1; have hb' := hh.2.le; gcongr)

theorem joint_window (hg : 1 < γ) (hT : 0 < T) (hr : 0 < ρ)
    (hu : Admissible γ L T U) (hb : Budget L T p ρ U)
    (hw : 0 < w) (hl : w < L) (hJ : 0 ≤ J)
    (hP : ∀ k, 0 < k → k < L → (∫ t, ∫ x, |P γ k U t x| ∂dx (L-k) ∂dx T) ≤ J) :
    Integrable (fun z => ρ*window w (pDiff γ) U z + window w vSq U z) (slab (L-w) T) ∧
      (∫ t, ∫ x, ρ*window w (pDiff γ) U (t,x) + window w vSq U (t,x)
        ∂dx (L-w) ∂dx T) ≤ w*(2*w^2*ρ^2 + 3*w*ρ*J) := by
  obtain ⟨hi,hi'⟩ := diff_window hu hw hl hJ hP
  obtain ⟨hj,hj'⟩ := sq_window hg hT hr hu hb hw hl hJ hP
  have : IsFiniteMeasure (dx T) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx (L-w)) := by unfold dx; infer_instance
  have h := hi.const_mul ρ
  refine ⟨h.add hj,?_⟩
  have he : (∫ t, ∫ x, ρ*window w (pDiff γ) U (t,x) + window w vSq U (t,x)
        ∂dx (L-w) ∂dx T) =
      ρ*(∫ t, ∫ x, window w (pDiff γ) U (t,x) ∂dx (L-w) ∂dx T) +
      ∫ t, ∫ x, window w vSq U (t,x) ∂dx (L-w) ∂dx T := by
    rw [← integral_const_mul,← integral_add (hi.integral_prod_left.const_mul ρ) hj.integral_prod_left]
    apply integral_congr_ae
    filter_upwards [hi.prod_right_ae,hj.prod_right_ae] with t ht ht'
    rw [integral_add (ht.const_mul ρ) ht',integral_const_mul]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hi' hr.le,hj']

end Glass.EntropyLocal12
