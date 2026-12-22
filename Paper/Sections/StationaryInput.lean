import Paper.Sections.BookStationary
import Paper.Sections.BookMotion

/-! §8.2. At a stationary label the a,d source is an incoming gain.
Both other rows are bounded proportionally to the local k density. -/
noncomputable section
open scoped Classical
namespace Glass.CrossingBook

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] (P : CrossingBook ι κ ν)

def source (r : ν) := if P.dest = r then ∑ l, ∑ i, P.yad l i else 0

def driftK (r : ν) := (∑ l, P.yak l r) + ∑ i, P.ykd r i

theorem rate_stationary (r : ν) : P.rate (lk r) = P.driftK r + P.source r := by
  rw [P.rate_k,driftK,source,add_assoc,add_comm]

omit [Fintype ν] in
theorem source_pos (hy : ∀ l i, 0 ≤ P.yad l i) (r : ν) : 0 ≤ P.source r := by
  unfold source
  split
  · exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => hy l i
  exact le_rfl

variable {P} {h B : ℝ} {a : ι → ℝ} {d : κ → ℝ} {k : ν → ℝ}
    {M : Labels ι κ ν → GasMatrix} {Tad : ι → κ → GasMatrix}
    {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}

theorem Rules.driftK_bound (hr : P.Rules h B a d k M Tad Tak Tkd)
    (hh : 0 < h) (hB : 0 ≤ B) (ha : ∀ l, 0 ≤ a l) (hd : ∀ i, 0 ≤ d i)
    (hk : ∀ r, 0 ≤ k r) (r : ν) :
    |P.driftK r| ≤ 36*B*k r*((∑ l, a l)+(∑ i, d i)) := by
  rw [driftK,mul_add,Finset.mul_sum,Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
  · rw [mul_assoc (36*B),mul_comm (k r)]
    exact (hr.ak l r).stationary_bound hh hB (Or.inl rfl) (ha l) (hk r)
  · rw [mul_assoc (36*B)]
    exact (hr.kd r i).stationary_bound hh hB (Or.inr rfl) (hk r) (hd i)

end Glass.CrossingBook
