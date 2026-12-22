import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! §§7.2, 9.2. Normalized leaf shapes and the lower bound for a
stationary label in its cell. Supports here are topological supports. -/
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
namespace Glass

structure IsLeafKernel (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  nonneg : ∀ x, 0 ≤ φ x
  support : tsupport φ ⊆ Ioo (-1) 1
  integral : (∫ x, φ x) = 1
  lower : ∀ x ∈ Icc (-5/8 : ℝ) (5/8), 1/2 ≤ φ x

/-- The unnormalized bump has height one on the prescribed core.
Its integral is at most the length of its support, which is less than two. -/
theorem exists_leaf_kernel : ∃ φ, IsLeafKernel φ := by
  let f : ContDiffBump (0:ℝ) := ⟨5/8, 7/8, by norm_num, by norm_num⟩
  refine ⟨f.normed volume, f.contDiff_normed, f.nonneg_normed, ?_, f.integral_normed, ?_⟩
  · rw [f.tsupport_normed_eq]
    intro x hx
    rw [mem_closedBall, Real.dist_eq, sub_zero] at hx
    change |x| ≤ 7/8 at hx
    exact abs_lt.mp (by linarith : |x| < 1)
  · intro x hx
    have hm : x ∈ closedBall (0:ℝ) f.rIn := by
      rw [mem_closedBall, Real.dist_eq, sub_zero]
      change |x| ≤ 5/8
      exact abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
    have hi := f.integral_le_measure_closedBall volume
    rw [Real.volume_real_closedBall f.rOut_pos.le] at hi
    change (∫ y, f y) ≤ 2 * (7/8 : ℝ) at hi
    rw [f.normed_def, f.one_of_mem_closedBall hm, le_div_iff₀ (f.integral_pos (μ := volume))]
    linarith

def leafShape (φ : ℝ → ℝ) (r x : ℝ) := r⁻¹ * φ (x/r)

variable {φ : ℝ → ℝ} {r w x y c : ℝ}

theorem leafShape_nonneg (h : IsLeafKernel φ) (hr : 0 < r) (x : ℝ) :
    0 ≤ leafShape φ r x :=
  mul_nonneg (inv_pos.mpr hr).le (h.nonneg _)

theorem leafShape_smooth (h : IsLeafKernel φ) (r : ℝ) :
    ContDiff ℝ ∞ (leafShape φ r) :=
  contDiff_const.mul (h.smooth.comp (contDiff_id.div_const r))

theorem leafShape_support (h : IsLeafKernel φ) (hr : 0 < r) :
    tsupport (leafShape φ r) ⊆ Ioo (-r) r := by
  have ht : tsupport (leafShape φ r) ⊆ (fun x => x/r) ⁻¹' tsupport φ := by
    apply closure_minimal _ ((isClosed_tsupport φ).preimage (continuous_id.div_const r))
    intro z hz
    exact subset_closure (show φ (z/r) ≠ 0 from right_ne_zero_of_mul hz)
  intro z hz
  have he : z/r ∈ Ioo (-1:ℝ) 1 := h.support (ht hz)
  exact ⟨by linarith [(lt_div_iff₀ hr).mp he.1], by linarith [(div_lt_iff₀ hr).mp he.2]⟩

theorem leafShape_zero (h : IsLeafKernel φ) (hr : 0 < r) (hx : r ≤ |x|) :
    leafShape φ r x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun ht => hx.not_gt (abs_lt.mpr (leafShape_support h hr ht)))

theorem leafShape_compact (h : IsLeafKernel φ) (hr : 0 < r) :
    HasCompactSupport (leafShape φ r) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    ((leafShape_support h hr).trans Ioo_subset_Icc_self)

theorem leafShape_integrable (h : IsLeafKernel φ) (hr : 0 < r) :
    Integrable (leafShape φ r) :=
  (leafShape_smooth h r).continuous.integrable_of_hasCompactSupport (leafShape_compact h hr)

theorem leafShape_integral (h : IsLeafKernel φ) (hr : 0 < r) :
    (∫ x, leafShape φ r x) = 1 := by
  unfold leafShape
  rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos hr, h.integral,
    smul_eq_mul, mul_one, inv_mul_cancel₀ hr.ne']

theorem leafShape_translate (h : IsLeafKernel φ) (hr : 0 < r) (c : ℝ) :
    ContDiff ℝ ∞ (fun x => leafShape φ r (x-c)) ∧
    (∀ x, 0 ≤ leafShape φ r (x-c)) ∧
    tsupport (fun x => leafShape φ r (x-c)) ⊆ Ioo (c-r) (c+r) ∧
    Integrable (fun x => leafShape φ r (x-c)) ∧ (∫ x, leafShape φ r (x-c)) = 1 := by
  have hc : ContDiff ℝ ∞ (fun x => leafShape φ r (x-c)) :=
    (leafShape_smooth h r).comp (contDiff_id.sub contDiff_const)
  have hs : tsupport (fun x => leafShape φ r (x-c)) ⊆ Ioo (c-r) (c+r) := by
    have ht : tsupport (fun x => leafShape φ r (x-c)) ⊆
        (fun x => x-c) ⁻¹' tsupport (leafShape φ r) := by
      apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_id.sub continuous_const))
      exact fun x hx => subset_closure (show leafShape φ r (x-c) ≠ 0 from hx)
    intro x hx
    have hx' : x-c ∈ Ioo (-r) r := leafShape_support h hr (ht hx)
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  refine ⟨hc, fun _ => leafShape_nonneg h hr _, hs, ?_, ?_⟩
  · exact hc.continuous.integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs.trans Ioo_subset_Icc_self))
  · rw [integral_sub_right_eq_self, leafShape_integral h hr]

theorem leafShape_stationary (h : IsLeafKernel φ) (hw : 0 < w) (hy : |y-c| ≤ w) :
    1/(4*w) ≤ leafShape φ (2*w) (y-c) := by
  have hp : 0 < 2*w := by positivity
  have he : (y-c)/(2*w) ∈ Icc (-5/8 : ℝ) (5/8) :=
    ⟨(le_div_iff₀ hp).mpr (by linarith [(abs_le.mp hy).1]),
     (div_le_iff₀ hp).mpr (by linarith [(abs_le.mp hy).2])⟩
  calc
    _ = (2*w)⁻¹ * (1/2) := by field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.lower _ he) (inv_pos.mpr hp).le

theorem leafShape_stationary_support (h : IsLeafKernel φ)
    (hw : 0 < w) (hs : w ≤ 1/16) (hc : c ∈ Icc (-1/8 : ℝ) (9/8)) :
    tsupport (fun y => leafShape φ (2*w) (y-c)) ⊆ Ioo (-1/4) (5/4) := by
  apply (leafShape_translate h (show 0 < 2*w by positivity) c).2.2.1.trans
  exact Ioo_subset_Ioo (by linarith [hc.1]) (by linarith [hc.2])

end Glass
