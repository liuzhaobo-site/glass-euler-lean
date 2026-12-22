import Next.MeetingBudget

open Finset
namespace Glass.MeetingOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} {L R : ℕ → Finset ι}

theorem stock_increment (H : MeetingOrder ι N L R) (w : ι → ℝ) (n : ℕ) :
    H.stock w (n+1) - H.stock w n = ∑ i ∈ univ.filter (fun i => H.born i = n+1), w i := by
  unfold stock
  have hs : univ.filter (fun i => H.born i ≤ n) ⊆ univ.filter (fun i => H.born i ≤ n+1) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans (Nat.le_succ n)⟩
  rw [← sum_sdiff_eq_sub hs]
  congr 1
  ext i
  simp only [mem_sdiff,mem_filter,mem_univ,true_and]
  omega

/-- Prefix bound derived from single-event birth costs and local order rules.
Weights are the masses at birth, hence can pay for labels that shrink later. -/
theorem prefix_mass (H : MeetingOrder ι N L R) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {C : ℝ} (hc : 0 ≤ C) (hs : 8*C*H.stock w 0 ≤ 1)
    (hcost : ∀ k < N, (∑ i ∈ univ.filter (fun i => H.born i = k+1), w i) ≤
      C * (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j)) :
    ∀ n ≤ N, H.stock w n - H.stock w 0 ≤ 8*C*H.moving w 0*H.stock w 0 ∧
      H.stock w n - H.stock w 0 ≤ H.moving w 0 ∧
      (∑ k ∈ range n, (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j)) ≤
        8*H.moving w 0*H.stock w 0 := by
  let B (n : ℕ) := H.stock w n - H.stock w 0
  let Q (n : ℕ) := ∑ k ∈ range n, (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j)
  have ha (n : ℕ) : 0 ≤ H.moving w n := sum_nonneg (fun i _ => hw i)
  have hv := (H.moving_le w hw 0).1
  have hn (n : ℕ) (_ : n ≤ N) : 0 ≤ B n := by
    apply sub_nonneg.mpr
    unfold stock
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans (Nat.zero_le _)⟩)
      (fun i _ _ => hw i)
  have hb (n : ℕ) (h : n ≤ N) : B n ≤ C*Q n := by
    unfold B Q
    rw [← sum_range_sub (H.stock w) n,mul_sum]
    apply sum_le_sum
    intro k hk
    rw [H.stock_increment,← mul_assoc]
    exact hcost k ((mem_range.mp hk).trans_le h)
  have hq (n : ℕ) (h : n < N) :
      Q (n+1) ≤ 2*(H.moving w 0+B n)*(H.stock w 0+B n) := by
    unfold B
    rw [show H.stock w 0 + (H.stock w n - H.stock w 0) = H.stock w n by ring]
    exact (H.prefix_charge w hw n h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (H.moving_le w hw n).2 (by norm_num))
      ((ha n).trans (H.moving_le w hw n).1))
  intro n h
  obtain ⟨h₁,h₂,h₃⟩ := mass_closure N B Q (ha 0) hv hc hs (sub_self _) hn hb hq n h
  refine ⟨h₁,h₂,?_⟩
  rcases (Nat.zero_le n).eq_or_lt with he|hp
  · subst n
    rw [range_zero,sum_empty]
    exact mul_nonneg (mul_nonneg (by norm_num) (ha 0)) ((ha 0).trans hv)
  exact h₃ hp

end Glass.MeetingOrder

