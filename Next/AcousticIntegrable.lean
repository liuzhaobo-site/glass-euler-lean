import Next.PassiveSlice
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set MeasureTheory
namespace Glass

variable {ι : Type*} [Fintype ι]

/-- Expand a right-continuous acoustic slice into its individual vector jumps. -/
theorem acousticSlice_sum (γ : ℝ) (x : ι → ℝ) (f : ι → SliceFront) (z : ℝ) :
    acousticSlice γ x f z = ∑ i, if x i ≤ z then
      acousticPair (((f i).deltaState γ).1, ((f i).deltaState γ).2.1) else 0 := by
  let w := fun i => (((f i).deltaState γ).1, ((f i).deltaState γ).2.1)
  have he : (leftTailSum x (fun i => (w i).1) z, leftTailSum x (fun i => (w i).2) z) =
      ∑ i, if x i ≤ z then w i else 0 := by
    apply Prod.ext <;> simp only [leftTailSum, Prod.fst_sum, Prod.snd_sum] <;>
      refine Finset.sum_congr rfl fun i _ => ?_ <;> split <;> rfl
  change acousticPair (leftTailSum x (fun i => (w i).1) z, leftTailSum x (fun i => (w i).2) z) = _
  rw [he, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp [w]

theorem acoustic_integrable (γ : ℝ) (x : ι → ℝ) (f : ι → SliceFront) :
    Integrable (acousticSlice γ x f) (dx 1) := by
  have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
  rw [funext (acousticSlice_sum γ x f)]
  refine integrable_finsetSum _ fun i _ => ?_
  exact (integrable_const (acousticPair (((f i).deltaState γ).1,
    ((f i).deltaState γ).2.1))).indicator (measurableSet_Ici (a := x i))

end Glass
