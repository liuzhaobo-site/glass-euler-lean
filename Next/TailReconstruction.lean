import Next.TailVariation
import Mathlib.Data.Fintype.Fin

open Finset
namespace Glass

theorem tail_total (n : ℕ) (u : ℕ → ℝ) :
    (∑ i : Fin n, (u (i.val+1) - u i.val)) = u n - u 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => u (k+1) - u k), sum_range_sub]

/-- The jumps at or to the left of y form an initial segment, including
all fronts positioned exactly at y. Its sum recovers the state relative
to the left constant tail. -/
theorem tail_reconstruction {n : ℕ} (x : Fin n → ℝ) (u : ℕ → ℝ)
    (hx : Monotone x) (y : ℝ) :
    leftTailSum x (fun i => u (i.val+1) - u i.val) y =
      u (Finset.univ.filter fun i => x i ≤ y).card - u 0 := by
  let S := Finset.univ.filter fun i => x i ≤ y
  have hinj : Function.Injective (Fin.val : Fin n → ℕ) := fun _ _ h => Fin.ext h
  have he : S.image Fin.val = range S.card := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      exact mem_range.mpr ((Fin.lt_card_filter_univ_iff_apply_of_imp (j := i)
        (fun j => x j ≤ y) (fun _ _ h h' => (hx h).trans h')).mpr (mem_filter.mp hi).2)
    · rw [card_range,card_image_of_injective S hinj]
  rw [leftTailSum, ← sum_filter]
  change (∑ i ∈ S, (u (i.val+1) - u i.val)) = u S.card - u 0
  rw [← sum_image (f := fun k => u (k+1) - u k) hinj.injOn,he,sum_range_sub]

end Glass
