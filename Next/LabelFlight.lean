import Next.FreshFlight

open Finset Set
namespace Glass.MeetingOrder

variable {ι : Type*} [Fintype ι] {N : ℕ} {L R : ℕ → Finset ι}

/-- Follow a surviving initial acoustic label across the changes of
position index and speed at events. The displacement law is only used
for labels surviving the transition to the next layer. -/
theorem label_flight (H : MeetingOrder ι N L R) {n : ℕ} (hn : n ≤ N)
    (t : ℕ → ℝ) (X v : ℕ → ℕ → ℝ) {a b : ℝ}
    (ht : StrictMonoOn t (Set.Iic n)) (ht₀ : t 0 = 0) (ht₄ : t n = 4)
    (hx : ∀ i, H.born i = 0 → 0 < H.died i → X 0 (H.pos 0 i) ∈ Icc a b)
    (hstep : ∀ k < N, ∀ i, H.born i ≤ k → k+1 < H.died i →
      X (k+1) (H.pos (k+1) i) = X k (H.pos k i) + (t (k+1)-t k)*v k (H.pos k i))
    (hspeed : ∀ k < N, ∀ i, H.born i ≤ k → k < H.died i →
      (H.family i = 0 → v k (H.pos k i) < -(1/2)) ∧
      (H.family i = 2 → 1/2 < v k (H.pos k i))) :
    (∀ j i, i ∈ H.activeAt n j 0 → H.born i = 0 → DirectFlight a b (X n j) false) ∧
    (∀ j i, i ∈ H.activeAt n j 2 → H.born i = 0 → DirectFlight a b (X n j) true) := by
  have flight (right : Bool) (j : ℕ) (i : ι)
      (hi : i ∈ H.activeAt n j (if right then 2 else 0)) (hb : H.born i = 0) :
      DirectFlight a b (X n j) right := by
    obtain ⟨hp,_,hd,hf⟩ := (mem_filter.mp hi).2
    have hborn (k : ℕ) : H.born i ≤ k := hb.le.trans (Nat.zero_le k)
    refine ⟨n,t,(fun k => X k (H.pos k i)),(fun k => v k (H.pos k i)),ht,ht₀,ht₄,
      hx i hb ((Nat.zero_le n).trans_lt hd),congrArg (X n) hp,?_,?_⟩
    · intro k hk
      exact hstep k (hk.trans_le hn) i (hborn k) ((Nat.succ_le_of_lt hk).trans_lt hd)
    intro k hk
    have hv := hspeed k (hk.trans_le hn) i (hborn k) (hk.trans hd)
    cases right
    · exact hv.1 hf
    · exact hv.2 hf
  exact ⟨flight false,flight true⟩

end Glass.MeetingOrder
