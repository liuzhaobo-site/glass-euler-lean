import Paper.Sections.BookTrial

/-! §8.2. Stationary production by the three row types. The first row
is kept separate to retain its stronger smallness from the column estimates. -/
open scoped Classical
namespace Glass

theorem SolvedEntry.stationary_bound {h B σ q p D f y : ℝ} {L O I S T : GasMatrix}
    (he : SolvedEntry h B σ q p D f y L O I S T) (hh : 0 < h) (hB : 0 ≤ B)
    (hσ : σ = 1 ∨ σ = -1) (hq : 0 ≤ q) (hp : 0 ≤ p) :
    |y| ≤ 36*B*(q*p) := by
  rcases he with ⟨_,rfl,_⟩ | ⟨A,hA,hs,hf⟩
  · rw [abs_zero]
    positivity
  obtain ⟨_,hu,hy⟩ := hs.coefficients hf hh hA hq hp hσ
  refine (hy.trans (mul_le_mul_of_nonneg_left hu (by positivity))).trans_eq ?_
  field_simp
  ring

namespace CrossingBook
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {h B : ℝ}
    {P : CrossingBook ι κ ν} {a : ι → ℝ} {d : κ → ℝ} {k : ν → ℝ}
    {M : Labels ι κ ν → GasMatrix} {Tad : ι → κ → GasMatrix}
    {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}

private theorem row_sum_bound {u : ι → ℝ} {v : κ → ℝ} {C : ℝ} {f : ι → κ → ℝ}
    (h : ∀ i j, |f i j| ≤ C * (u i * v j)) :
    ∑ i, |∑ j, f i j| ≤ C * ((∑ i, u i) * (∑ j, v j)) := by
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h i j)

theorem Rules.stationary (hr : P.Rules h B a d k M Tad Tak Tkd)
    (hh : 0 < h) (hB : 0 ≤ B) (ha : ∀ l, 0 ≤ a l) (hd : ∀ i, 0 ≤ d i)
    (hk : ∀ r, 0 ≤ k r) {C : ℝ} (hc : ∀ l i, |P.yad l i| ≤ C * (a l * d i)) :
    (∑ r, |P.rate (lk r)|) ≤ C*((∑ l, a l)*(∑ i, d i)) +
      36*B*((∑ r, k r)*(∑ l, a l)) + 36*B*((∑ r, k r)*(∑ i, d i)) := by
  have hak (r : ν) (l : ι) : |P.yak l r| ≤ 36*B*(k r*a l) := by
    rw [mul_comm (k r)]
    exact (hr.ak l r).stationary_bound hh hB (Or.inl rfl) (ha l) (hk r)
  have hkd (r : ν) (i : κ) : |P.ykd r i| ≤ 36*B*(k r*d i) :=
    (hr.kd r i).stationary_bound hh hB (Or.inr rfl) (hk r) (hd i)
  calc
    _ ≤ ∑ r, (|(if P.dest = r then ∑ l, ∑ i, P.yad l i else 0)| +
          |∑ l, P.yak l r| + |∑ i, P.ykd r i|) := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [P.rate_k]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
      refine add_le_add (add_le_add ?_ (row_sum_bound (f := fun r l => P.yak l r) hak))
        (row_sum_bound hkd)
      simp only [apply_ite abs,abs_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (row_sum_bound hc)

end CrossingBook
end Glass
