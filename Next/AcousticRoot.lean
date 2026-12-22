import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

open Set
namespace Glass

/-- Invert a scalar acoustic matching function with a positive slope bound
on a closed interval. The endpoint case includes a zero radius. -/
theorem acoustic_root {F : ℝ → ℝ} {R m x y : ℝ} (hm : 0 < m) (hR : 0 ≤ R)
    (hf : ContinuousOn F (Icc (x-R) (x+R)))
    (hd : ∀ t ∈ Icc (x-R) (x+R), DifferentiableAt ℝ F t ∧ m ≤ deriv F t)
    (he : |y-F x| ≤ m*R) :
    ∃ z ∈ Icc (x-R) (x+R), F z = y ∧ m*|z-x| ≤ |y-F x| ∧
      ∀ w ∈ Icc (x-R) (x+R), F w = y → w = z := by
  have hs := (convex_Icc (x-R) (x+R)).mul_sub_le_image_sub_of_le_deriv hf
    (fun t ht => (hd t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (hd t (interior_subset ht)).2)
  have hx : x ∈ Icc (x-R) (x+R) := ⟨sub_le_self x hR,le_add_of_nonneg_right hR⟩
  have hI := hx.1.trans hx.2
  have hy : y ∈ Icc (F (x-R)) (F (x+R)) := by
    constructor
    · linarith only [(abs_le.mp he).1, hs _ (left_mem_Icc.mpr hI) _ hx hx.1]
    · linarith only [(abs_le.mp he).2, hs _ hx _ (right_mem_Icc.mpr hI) hx.2]
  obtain ⟨z,hz,heq⟩ := intermediate_value_Icc hI hf hy
  have hdist (u v : ℝ) (hu : u ∈ Icc (x-R) (x+R)) (hv : v ∈ Icc (x-R) (x+R)) :
      m*|u-v| ≤ |F u-F v| := by
    rcases le_total v u with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (hs v hv u hu h).trans (le_abs_self _)
    · rw [abs_sub_comm u v, abs_sub_comm (F u) (F v), abs_of_nonneg (sub_nonneg.mpr h)]
      exact (hs u hu v hv h).trans (le_abs_self _)
  refine ⟨z,hz,heq,by rw [← heq]; exact hdist z x hz hx,?_⟩
  intro w hw hw'
  have h := hdist w z hw hz
  rw [hw',heq,sub_self,abs_zero] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (le_of_mul_le_mul_left (h.trans_eq (mul_zero m).symm) hm) (abs_nonneg _)))

end Glass
