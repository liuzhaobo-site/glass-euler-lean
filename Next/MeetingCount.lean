import Next.MeetingOrder
import Mathlib.Data.Finset.Prod

open Finset
namespace Glass.MeetingOrder

variable {ι : Type*} {N : ℕ} {L R : ℕ → Finset ι}

/-- Record each witness pair in A × B, regardless of its spatial order.
Even a reversal between two meetings is excluded by the order invariant. -/
theorem count_events_either (H : MeetingOrder ι N L R) (S : Finset ℕ) (A B : Finset ι)
    (hs : ∀ k ∈ S, k < N)
    (hw : ∀ k ∈ S, ∃ i ∈ L k, ∃ j ∈ R k,
      (i ∈ A ∧ j ∈ B) ∨ (j ∈ A ∧ i ∈ B)) :
    S.card ≤ A.card * B.card := by
  let meets (k : ℕ) (z : ι × ι) :=
    (z.1 ∈ L k ∧ z.2 ∈ R k) ∨ (z.2 ∈ L k ∧ z.1 ∈ R k)
  have hex (k : S) : ∃ z : ↥(A ×ˢ B), meets k.val z.val := by
    obtain ⟨i,hi,j,hj,h⟩ := hw k.val k.property
    rcases h with h|h
    · exact ⟨⟨(i,j),mem_product.mpr h⟩,Or.inl ⟨hi,hj⟩⟩
    · exact ⟨⟨(j,i),mem_product.mpr h⟩,Or.inr ⟨hi,hj⟩⟩
  let f (k : S) := Classical.choose (hex k)
  have hf (k : S) : meets k.val (f k).val := Classical.choose_spec (hex k)
  have hne (a b : S) (hab : a.val < b.val) : f a ≠ f b := by
    intro he
    have ha := hf a
    rw [he] at ha
    have h := H.once a.val (hs _ a.property) b.val (hs _ b.property) hab
    rcases ha with ⟨hi,hj⟩|⟨hj,hi⟩
    · obtain ⟨h₁,h₂⟩ := h _ hi _ hj
      exact (hf b).elim h₁ h₂
    · obtain ⟨h₁,h₂⟩ := h _ hj _ hi
      exact (hf b).elim h₂ h₁
  rw [← card_product]
  refine card_le_card_of_injective (f := f) ?_
  intro a b he
  apply Subtype.ext
  exact le_antisymm (le_of_not_gt fun h => hne b a h he.symm)
    (le_of_not_gt fun h => hne a b h he)

theorem count_events (H : MeetingOrder ι N L R) (S : Finset ℕ) (A B : Finset ι)
    (hs : ∀ k ∈ S, k < N)
    (hw : ∀ k ∈ S, ∃ i ∈ L k, ∃ j ∈ R k, i ∈ A ∧ j ∈ B) :
    S.card ≤ A.card * B.card := by
  refine H.count_events_either S A B hs ?_
  intro k hk
  obtain ⟨i,hi,j,hj,h⟩ := hw k hk
  exact ⟨i,hi,j,hj,Or.inl h⟩

end Glass.MeetingOrder
