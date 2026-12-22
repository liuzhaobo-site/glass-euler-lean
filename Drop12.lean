import Budget12
open Finset
noncomputable section
namespace Glass.New12.Transfers
variable {ι : Type} {N : ℕ} (a : Transfers ι N)

def drop (k : ℕ) (i : ι) := a.weight i k - a.weight i (k+1)
theorem drop_nn (k : ℕ) (i : ι) : 0 ≤ a.drop k i :=
  sub_nonneg.mpr (a.decreasing i (Nat.le_succ _))

theorem drop_total (n : ℕ) (i : ι) :
    ∑ k ∈ range n, a.drop k i = a.amount i - a.weight i n := by
  have he : ∀ k, a.drop k i = -(a.weight i (k+1) - a.weight i k) := fun k => (neg_sub _ _).symm
  simp_rw [he,sum_neg_distrib,sum_range_sub,neg_sub]
  rfl

def dir (i : ι) : ℝ := if a.kind i = 2 then if a.sign i = some true then -1 else 1 else 0

variable [Fintype ι]
theorem protect (P R : ι → Prop) [DecidablePred P] [DecidablePred R]
    (hp : ∀ i, P i → a.dir i = -1)
    (n : ℕ) (sep : ∀ k < n, ∀ i, P i → 0 < a.drop k i → ∀ j, R j → a.drop k j = 0) :
    (∑ i with P i, (a.amount i - a.weight i n)) ≤
    (∑ k ∈ range n, |∑ i, a.dir i * a.drop k i|) +
    ∑ i with a.dir i = 1 ∧ ¬R i, a.amount i := by
  let bad := univ.filter (fun i => a.dir i = 1 ∧ ¬R i)
  have ht : ∑ k ∈ range n, ∑ i ∈ bad, a.drop k i ≤ ∑ i ∈ bad, a.amount i := by
    rw [sum_comm]
    exact sum_le_sum fun i _ => by rw [a.drop_total]; exact sub_le_self _ (a.nn i n)
  refine le_trans ?_ (add_le_add le_rfl ht)
  simp_rw [← a.drop_total]
  rw [sum_comm,← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  by_cases he : ∃ i, P i ∧ 0 < a.drop k i
  · obtain ⟨i,hi,hq⟩ := he
    refine le_trans ?_ (add_le_add (neg_le_abs _) le_rfl)
    rw [← sum_neg_distrib]
    unfold bad
    rw [sum_filter,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have hd := a.drop_nn k j
    by_cases hj : R j
    · simp [sep k (mem_range.mp hk) i hi hq j hj]
    by_cases hj' : P j
    · norm_num [hj',hp j hj']
    have hdir : a.dir j = -1 ∨ a.dir j = 1 ∨ a.dir j = 0 := by
      unfold dir
      split_ifs <;> simp
    rcases hdir with h|h|h <;> norm_num [h,hj,hj',hd]
  · push Not at he
    rw [sum_eq_zero (fun i hi => le_antisymm (he i (mem_filter.mp hi).2) (a.drop_nn k i))]
    exact add_nonneg (abs_nonneg _) (sum_nonneg fun i _ => a.drop_nn k i)
end Glass.New12.Transfers

