import Next.LinkGraph

open Finset
namespace Glass

/-- Restricting each row to the labels born at its rank makes the rows
disjoint, even when the same label occurs at several different ranks. -/
theorem unique_fresh {ι α : Type} [Fintype ι] [DecidableEq α]
    (E : ι → Finset α) (w : α → ℝ) (born : α → ℕ) (rank : ι → ℕ) (s : Finset α)
    (hw : ∀ a, 0 ≤ w a) (hs : ∀ i, ∀ a ∈ E i, a ∈ s)
    (hu : ∀ i j, rank i = rank j → ∀ a ∈ E i, a ∈ E j → i = j) :
    (∑ i, ∑ a ∈ (E i).filter (fun a => born a = rank i), w a) ≤ ∑ a ∈ s, w a := by
  let A (i : ι) := (E i).filter (fun a => born a = rank i)
  have hd : Set.PairwiseDisjoint (↑(univ : Finset ι)) A := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun a hi hj => ?_
    obtain ⟨hi', hri⟩ := mem_filter.mp hi
    obtain ⟨hj', hrj⟩ := mem_filter.mp hj
    exact hij (hu i j (hri.symm.trans hrj) a hi' hj')
  have hsub : univ.biUnion A ⊆ s := by
    intro a ha
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ha
    exact hs i a (mem_filter.mp hi).1
  change (∑ i, ∑ a ∈ A i, w a) ≤ _
  rw [← sum_biUnion hd]
  exact sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hw a

end Glass
