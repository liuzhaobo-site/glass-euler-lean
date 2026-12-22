import Next.BirthCount
import Next.MeetingCount

open Finset
namespace Glass.MeetingOrder

/-- Upper bound on the number of front representatives of order at most r.
These markers count fronts, not individual increments of their mass. -/
def markerBound (I J : ℕ) : ℕ → ℕ
  | 0 => I
  | r+1 => I + J * (markerBound I J r)^2

variable {ι : Type*} [DecidableEq ι] {N : ℕ} {L R : ℕ → Finset ι}

/-- The bound is independent of the length of the proposed finite prefix.
Birth of a genuinely new marker requires two lower-order inputs. -/
theorem event_bound (H : MeetingOrder ι N L R) (P : Finset ι) (g : ι → ℕ)
    (I J m : ℕ) (hi : (P.filter (fun i => H.born i = 0)).card ≤ I)
    (hnew : ∀ i ∈ P, H.born i ≠ 0 → ∃ k < N, H.born i = k+1 ∧
      (∃ l ∈ L k, l ∈ P ∧ g l < g i) ∧ (∃ j ∈ R k, j ∈ P ∧ g j < g i))
    (hc : ∀ k < N, (P.filter (fun i => H.born i = k+1)).card ≤ J)
    (hm : ∀ k < N, (∃ l ∈ L k, l ∈ P ∧ g l ≤ m) ∧
      (∃ j ∈ R k, j ∈ P ∧ g j ≤ m)) :
    N ≤ (markerBound I J m)^2 := by
  classical
  let A := fun r => P.filter (fun i => g i ≤ r)
  have ha (r : ℕ) : (A r).card ≤ markerBound I J r := by
    induction r with
    | zero =>
      refine (card_le_card ?_).trans hi
      intro i hii
      obtain ⟨hip,hi0⟩ := mem_filter.mp hii
      refine mem_filter.mpr ⟨hip,?_⟩
      by_contra hn
      obtain ⟨k,_,_,⟨l,_,_,hl⟩,_⟩ := hnew i hip hn
      omega
    | succ r ih =>
      let S := (range N).filter (fun k =>
        ∃ i ∈ L k, ∃ j ∈ R k, i ∈ A r ∧ j ∈ A r)
      have hs (k : ℕ) (hk : k ∈ S) := mem_range.mp (mem_filter.mp hk).1
      have hcard := H.count_events S (A r) (A r) hs (fun k hk => (mem_filter.mp hk).2)
      have he : S.card ≤ (markerBound I J r)^2 :=
        hcard.trans (by rw [pow_two]; exact Nat.mul_le_mul ih ih)
      rw [markerBound]
      refine (H.count_births (A (r+1)) S J ?_ ?_).trans
        (Nat.add_le_add ((card_le_card ?_).trans hi) (Nat.mul_le_mul_left _ he))
      · intro i hii hn
        obtain ⟨hip,hg⟩ := mem_filter.mp hii
        obtain ⟨k,hk,hb,⟨l,hl,hlp,hgl⟩,j,hj,hjp,hgj⟩ := hnew i hip hn
        exact ⟨k,mem_filter.mpr ⟨mem_range.mpr hk,l,hl,j,hj,
          mem_filter.mpr ⟨hlp,by omega⟩,mem_filter.mpr ⟨hjp,by omega⟩⟩,hb⟩
      · intro k hk
        refine (card_le_card ?_).trans (hc k (hs k hk))
        intro i hii
        obtain ⟨hmem,heq⟩ := mem_filter.mp hii
        exact mem_filter.mpr ⟨(mem_filter.mp hmem).1,heq⟩
      · intro i hii
        obtain ⟨hmem,heq⟩ := mem_filter.mp hii
        exact mem_filter.mpr ⟨(mem_filter.mp hmem).1,heq⟩
  rw [pow_two]
  refine le_trans ?_ (Nat.mul_le_mul (ha m) (ha m))
  conv_lhs => rw [← card_range N]
  refine H.count_events (range N) (A m) (A m) (fun _ => mem_range.mp) ?_
  intro k hk
  obtain ⟨⟨l,hl,hlp,hgl⟩,j,hj,hjp,hgj⟩ := hm k (mem_range.mp hk)
  exact ⟨l,hl,j,hj,mem_filter.mpr ⟨hlp,hgl⟩,mem_filter.mpr ⟨hjp,hgj⟩⟩

end Glass.MeetingOrder

