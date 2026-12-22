import Next.LabelFlight

open Finset
namespace Glass.MeetingOrder

/-- Equal times do not move a front. Summing the displacements still
gives a strict bound because the total duration is four. The one-step
witness encodes only the endpoints for the exit test, not the intermediate path. -/
private theorem effective_flight {a b : ℝ} {n : ℕ} (t X v : ℕ → ℝ) (right : Bool)
    (ht : MonotoneOn t (Set.Iic n)) (ht₀ : t 0 = 0) (ht₄ : t n = 4)
    (hx : X 0 ∈ Set.Icc a b)
    (he : ∀ k < n, X (k+1) = X k + (t (k+1)-t k)*v k)
    (hv : ∀ k < n, if right then 1/2 < v k else v k < -(1/2)) :
    DirectFlight a b (X n) right := by
  let d : ℝ := if right then 1 else -1
  have hs (k : ℕ) (hk : k < n) : 1/2 < d*v k := by
    have hh := hv k hk
    cases right
    · change v k < -(1/2) at hh
      change 1/2 < (-1)*v k
      linarith only [hh]
    · change 1/2 < 1*v k
      rw [one_mul]
      exact hh
  have hp : ∃ k ∈ range n, 0 < t (k+1)-t k := by
    by_contra! h
    have hh := sum_nonpos h
    rw [sum_range_sub,ht₀,ht₄] at hh
    norm_num at hh
  obtain ⟨j,hj,hpos⟩ := hp
  have hd : (∑ k ∈ range n, (t (k+1)-t k)) < ∑ k ∈ range n, (2*d)*(X (k+1)-X k) := by
    refine sum_lt_sum ?_ ⟨j,hj,?_⟩
    · intro k hk
      have hk' := mem_range.mp hk
      have hn : 0 ≤ t (k+1)-t k := sub_nonneg.mpr (ht
        (Set.mem_Iic.mpr hk'.le) (Set.mem_Iic.mpr hk') (Nat.le_succ k))
      rw [he k hk']
      linarith only [mul_le_mul_of_nonneg_left (hs k hk').le hn]
    · rw [he j (mem_range.mp hj)]
      linarith only [mul_lt_mul_of_pos_left (hs j (mem_range.mp hj)) hpos]
  rw [← mul_sum,sum_range_sub,sum_range_sub,ht₀,ht₄] at hd
  refine ⟨1,(fun k => if k = 0 then 0 else 4),(fun k => if k = 0 then X 0 else X n),
    (fun _ => (X n-X 0)/4),?_,rfl,rfl,hx,rfl,?_,?_⟩
  · intro i _ k hk hik
    have hk' := Set.mem_Iic.mp hk
    have hi : i = 0 := by omega
    have hk₁ : k = 1 := by omega
    rw [hi,hk₁]
    norm_num
  · intro k hk
    have hk₀ : k = 0 := by omega
    rw [hk₀]
    norm_num
    ring
  · intro _ _
    cases right <;> norm_num [d] at hd ⊢ <;> linarith only [hd]

open Set

variable {ι : Type*} [Fintype ι] {N : ℕ} {L R : ℕ → Finset ι}

/-- The exit witnesses remain valid when several binary events are
recorded at one time. -/
theorem label_flight_mono (H : MeetingOrder ι N L R) {n : ℕ} (hn : n ≤ N)
    (t : ℕ → ℝ) (X v : ℕ → ℕ → ℝ) {a b : ℝ}
    (ht : MonotoneOn t (Set.Iic n)) (ht₀ : t 0 = 0) (ht₄ : t n = 4)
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
    rw [← hp]
    refine effective_flight t (fun k => X k (H.pos k i)) (fun k => v k (H.pos k i))
      right ht ht₀ ht₄ (hx i hb ((Nat.zero_le n).trans_lt hd)) ?_ ?_
    · intro k hk
      exact hstep k (hk.trans_le hn) i (hborn k) ((Nat.succ_le_of_lt hk).trans_lt hd)
    intro k hk
    have hv := hspeed k (hk.trans_le hn) i (hborn k) (hk.trans hd)
    cases right
    · exact hv.1 hf
    · exact hv.2 hf
  exact ⟨flight false,flight true⟩

end Glass.MeetingOrder
