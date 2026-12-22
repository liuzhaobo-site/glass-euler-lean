import Next.MeetingOrder
import Next.MeetingSum

open Finset
namespace Glass.MeetingOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N n : ℕ} {L R : ℕ → Finset ι}

/-- Localize the ordered-pair estimate to an arbitrary subset of events.
Only pairs having a member of generation at least r need to be charged. -/
theorem generation_meetings (H : MeetingOrder ι N L R) (w : ι → ℝ) (g : ι → ℕ)
    (hw : ∀ i, 0 ≤ w i) (r : ℕ) (S : Finset ℕ) (hn : n ≤ N)
    (hS : ∀ k ∈ S, k < n)
    (hm : ∀ k ∈ S, ∀ i ∈ L k, ∀ j ∈ R k, r ≤ g i ∨ r ≤ g j) :
    (∑ k ∈ S, (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j)) ≤
      2 * (∑ i with r ≤ g i, w i) * (∑ j, w j) := by
  let A (k : ℕ) := if k ∈ S then L k else ∅
  have hA (k : ℕ) (i : ι) (hi : i ∈ A k) : k ∈ S ∧ i ∈ L k := by
    by_cases hk : k ∈ S
    · exact ⟨hk,by simpa only [A,ite_eq_left hk] using hi⟩
    · simp [A,hk] at hi
  have hfilter : (range n).filter (· ∈ S) = S := by
    ext k
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun hk => ⟨hS k hk,hk⟩⟩
  have heq : (∑ k ∈ S, (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j)) =
      ∑ k ∈ range n, (∑ i ∈ A k, w i) * (∑ j ∈ R k, w j) := by
    rw [← hfilter,sum_filter]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ S <;> simp [A,hk]
  rw [heq]
  apply meeting_sum n A R w (univ.filter (fun i => r ≤ g i)) univ hw
  · intro k _ i hi j hj
    obtain ⟨hk,hi'⟩ := hA k i hi
    exact ⟨mem_univ _,mem_univ _,by simpa using hm k hk i hi' j hj⟩
  · intro a ha b hb hab i hi j hj hi' hj'
    exact (H.once a (lt_of_lt_of_le ha hn) b (lt_of_lt_of_le hb hn) hab i
      (hA a i hi).2 j hj).1 ⟨(hA b i hi').2,hj'⟩

/-- The event indexed by k creates labels with birth time k+1.
The initial labels have time zero and are all of generation zero.
The total counts each birth once, including labels that subsequently die. -/
theorem generation_charge (H : MeetingOrder ι N L R) (w : ι → ℝ) (g : ι → ℕ)
    (hw : ∀ i, 0 ≤ w i) (r : ℕ) (S : Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hborn : ∀ i, H.born i ≤ N) (hzero : ∀ i, H.born i = 0 → g i = 0)
    (hS : ∀ k ∈ S, k < N)
    (hm : ∀ k ∈ S, ∀ i ∈ L k, ∀ j ∈ R k, r ≤ g i ∨ r ≤ g j)
    (hnew : ∀ k < N, ∀ i, H.born i = k+1 → r+1 ≤ g i → k ∈ S)
    (hcost : ∀ k ∈ S, (∑ i with H.born i = k+1 ∧ r+1 ≤ g i, w i) ≤
      C * (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j)) :
    (∑ i with r+1 ≤ g i, w i) ≤ 2 * C * (∑ i, w i) * (∑ i with r ≤ g i, w i) := by
  let T (k : ℕ) := univ.filter (fun i => H.born i = k+1 ∧ r+1 ≤ g i)
  have hd : Set.PairwiseDisjoint (↑S) T := by
    intro a _ b _ hab
    refine disjoint_left.mpr fun i hi hj => ?_
    exact hab (Nat.succ.inj (((mem_filter.mp hi).2.1).symm.trans (mem_filter.mp hj).2.1))
  have heq : univ.filter (fun i => r+1 ≤ g i) = S.biUnion T := by
    ext i
    simp only [mem_biUnion,T,mem_filter,mem_univ,true_and]
    constructor
    · intro hi
      cases hk : H.born i with
      | zero => exact False.elim (by have := hzero i hk; omega)
      | succ k =>
        have hkN : k < N := by have := hborn i; omega
        exact ⟨k,hnew k hkN i hk hi,rfl,hi⟩
    · rintro ⟨_,_,_,hi⟩
      exact hi
  rw [heq,sum_biUnion hd]
  calc
    _ ≤ ∑ k ∈ S, C * ((∑ i ∈ L k, w i) * (∑ j ∈ R k, w j)) := by
      exact sum_le_sum fun k hk => (hcost k hk).trans_eq (mul_assoc _ _ _)
    _ = C * (∑ k ∈ S, (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j)) := (mul_sum ..).symm
    _ ≤ C * (2 * (∑ i with r ≤ g i, w i) * (∑ i, w i)) := mul_le_mul_of_nonneg_left
      (H.generation_meetings w g hw r S le_rfl hS hm) hC
    _ = _ := by ring

/-- A common per-event coefficient gives a geometric majorant at every
generation. It decays when twice the coefficient times the total is below one. -/
theorem generation_decay (H : MeetingOrder ι N L R) (w : ι → ℝ) (g : ι → ℕ)
    (hw : ∀ i, 0 ≤ w i) {C : ℝ} (hC : 0 ≤ C)
    (hborn : ∀ i, H.born i ≤ N) (hzero : ∀ i, H.born i = 0 → g i = 0)
    (h : ∀ r : ℕ, ∃ S : Finset ℕ, (∀ k ∈ S, k < N) ∧
      (∀ k ∈ S, ∀ i ∈ L k, ∀ j ∈ R k, r ≤ g i ∨ r ≤ g j) ∧
      (∀ k < N, ∀ i, H.born i = k+1 → r+1 ≤ g i → k ∈ S) ∧
      (∀ k ∈ S, (∑ i with H.born i = k+1 ∧ r+1 ≤ g i, w i) ≤
        C * (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j))) (r : ℕ) :
    (∑ i with r ≤ g i, w i) ≤ (2 * C * (∑ i, w i)) ^ r * (∑ i, w i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨S,hS,hm,hnew,hcost⟩ := h r
    refine (H.generation_charge w g hw r S hC hborn hzero hS hm hnew hcost).trans ?_
    rw [pow_succ',mul_assoc (2 * C * (∑ i, w i))]
    exact mul_le_mul_of_nonneg_left ih
      (mul_nonneg (mul_nonneg zero_le_two hC) (sum_nonneg fun i _ => hw i))

end Glass.MeetingOrder
