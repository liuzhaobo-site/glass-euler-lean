import Next.PostMap
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! §6.2. Global bounds at each derivative order for smooth constant-tail data. -/
open Filter Set
open scoped Topology ContDiff
namespace Glass

theorem tail_iterated_deriv_bound {f : ℝ → State} (hf : ContDiff ℝ ∞ f)
    (hl : ∀ x ≤ (-1/4:ℝ), f x = f (-1/4))
    (hr : ∀ x ≥ (5/4:ℝ), f x = f (5/4)) (k : ℕ) :
    ∃ M : ℝ, ∀ x, ‖iteratedDeriv k f x‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (-1/4:ℝ)) (b := 5/4)).exists_bound_of_continuousOn
    (hf.continuous_iteratedDeriv k (by simp)).continuousOn
  refine ⟨max M (max ‖f (-1/4)‖ ‖f (5/4)‖),fun x => ?_⟩
  rcases lt_or_ge x (-1/4) with hx | hx
  · have he : f =ᶠ[𝓝 x] (fun _ => f (-1/4)) := by
      filter_upwards [Iio_mem_nhds hx] with y hy using hl y (le_of_lt hy)
    rw [he.iteratedDeriv_eq k,iteratedDeriv_const]
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    split <;> simp
  rcases le_or_gt x (5/4) with hy | hy
  · exact (hM x ⟨hx,hy⟩).trans (le_max_left _ _)
  · have he : f =ᶠ[𝓝 x] (fun _ => f (5/4)) := by
      filter_upwards [Ioi_mem_nhds hy] with y hz using hr y (le_of_lt hz)
    rw [he.iteratedDeriv_eq k,iteratedDeriv_const]
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    split <;> simp

theorem tail_deriv_bound {f : ℝ → State} (hf : ContDiff ℝ ∞ f)
    (hl : ∀ x ≤ (-1/4:ℝ), f x = f (-1/4))
    (hr : ∀ x ≥ (5/4:ℝ), f x = f (5/4)) :
    ∃ M : ℝ, ∀ x, ‖deriv f x‖ ≤ M := by
  simpa only [iteratedDeriv_one] using tail_iterated_deriv_bound hf hl hr 1

end Glass
