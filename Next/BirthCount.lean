import Next.MeetingOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
namespace Glass.MeetingOrder

variable {ι : Type*} [DecidableEq ι] {N : ℕ} {L R : ℕ → Finset ι}

/-- Initial labels together with at most J new labels at each selected event. -/
theorem count_births (H : MeetingOrder ι N L R) (P : Finset ι) (S : Finset ℕ) (J : ℕ)
    (h : ∀ i ∈ P, H.born i ≠ 0 → ∃ k ∈ S, H.born i = k+1)
    (hc : ∀ k ∈ S, (P.filter (fun i => H.born i = k+1)).card ≤ J) :
    P.card ≤ (P.filter (fun i => H.born i = 0)).card + J*S.card := by
  let initial := P.filter (fun i => H.born i = 0)
  let newAt := fun k : ℕ => P.filter (fun i => H.born i = k+1)
  have hsub : P ⊆ initial ∪ S.biUnion newAt := by
    intro i hi
    by_cases hz : H.born i = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hz⟩)
    obtain ⟨k,hk,he⟩ := h i hi hz
    exact mem_union_right _ (mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hi,he⟩⟩)
  rw [Nat.mul_comm J]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le_card_mul S newAt J hc) _))

end Glass.MeetingOrder
