import Paper.Sections.CrossingBook

/-! Exact labelwise decomposition of (7.6) before any bounds on f or y.
Only ordinary d labels receive the launch weights. -/
noncomputable section
open scoped Classical
namespace Glass.CrossingBook

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] (P : CrossingBook ι κ ν)

theorem rate_a (l : ι) : P.rate (la l) = P.gain l - P.charge l := by
  simp [rate,gain,charge,rowAD,rowAK,rowKD,rowAllocation,send,sendSplit,atomSplit,
    la,ld,lk,ite_mul,Finset.sum_ite_irrel,sub_eq_add_neg,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp [Finset.sum_neg_distrib]

theorem rate_d (i : κ) : P.rate (ld i) = P.input i + P.birth i := by
  simp [rate,input,birth,rowAD,rowAK,rowKD,rowAllocation,send,sendSplit,atomSplit,
    la,ld,lk,ite_mul,mul_ite,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  ring

theorem rate_k (r : ν) : P.rate (lk r) =
    (if P.dest = r then ∑ l, ∑ i, P.yad l i else 0) +
      (∑ l, P.yak l r) + ∑ i, P.ykd r i := by
  simp [rate,rowAD,rowAK,rowKD,rowAllocation,send,sendSplit,atomSplit,
    la,ld,lk,ite_mul,Finset.sum_ite_irrel]

end Glass.CrossingBook
