import Next.PrefixMass
import Mathlib.Data.Fintype.BigOperators

open Finset
namespace Glass.MeetingOrder

/-- Each tracked label contributes at most once, even when several labels
share a front or a position is outside the observed list. -/
theorem location_mass {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} {L R : ℕ → Finset ι}
    (H : MeetingOrder ι N L R) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (n m : ℕ) (s : Finset ι) :
    (∑ j : Fin m, ∑ i ∈ s.filter (fun i => H.pos n i = j.val), w i) ≤ ∑ i ∈ s, w i := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ s.filter (fun i => H.pos n i = j), w i),
    sum_fiberwise_eq_sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hw i)

/-- The initial labels have birth time zero. Grouping all later births
up to the current event is bounded by the increase in cumulative mass. -/
theorem fresh_mass {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} {L R : ℕ → Finset ι}
    (H : MeetingOrder ι N L R) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (n m : ℕ) :
    (∑ j : Fin m, ∑ i ∈ (univ.filter (fun i => 0 < H.born i ∧ H.born i ≤ n)).filter
      (fun i => H.pos n i = j.val), w i) ≤ H.stock w n - H.stock w 0 := by
  refine (H.location_mass w hw n m _).trans_eq ?_
  have hs : univ.filter (fun i => H.born i ≤ 0) ⊆ univ.filter (fun i => H.born i ≤ n) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans (Nat.zero_le _)⟩
  unfold stock
  rw [← sum_sdiff_eq_sub hs]
  congr 1
  ext i
  simp only [mem_sdiff,mem_filter,mem_univ,true_and]
  omega

end Glass.MeetingOrder
