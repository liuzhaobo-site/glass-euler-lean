import Paper.Sections.AllocationTrial

/-! Recover strictly positive input densities from an actual nonzero transfer.
The two densities belong to the same pair before summation over labels. -/
open scoped Classical
namespace Glass

theorem SolvedEntry.inputs_pos {h B σ q p D f y : ℝ} {L O I S T : GasMatrix}
    (he : SolvedEntry h B σ q p D f y L O I S T) (hσ : σ = 1 ∨ σ = -1)
    (hq : 0 ≤ q) (hp : 0 ≤ p) (hx : f ≠ 0 ∨ y ≠ 0) : 0 < q ∧ 0 < p := by
  have hn : q*p ≠ 0 := by
    intro hz
    rcases he with ⟨rfl,rfl,_⟩ | ⟨A,hA,hs,hf⟩
    · simp at hx
    obtain ⟨_,hu,hy⟩ := hs.coefficients hf hs.h_pos hA hq hp hσ
    rw [mul_assoc (2*B/h),hz,mul_zero] at hu
    have hf₀ := abs_nonpos_iff.mp hu
    rw [hf₀,abs_zero,mul_zero] at hy
    exact hx.elim (fun h => h hf₀) (fun h => h (abs_nonpos_iff.mp hy))
  exact ⟨hq.lt_of_ne (left_ne_zero_of_mul hn).symm,hp.lt_of_ne (right_ne_zero_of_mul hn).symm⟩

namespace CrossingBook
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {h B : ℝ}
    {P : CrossingBook ι κ ν} {a : ι → ℝ} {d : κ → ℝ} {k : ν → ℝ}
    {M : Labels ι κ ν → GasMatrix} {Tad : ι → κ → GasMatrix}
    {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}

theorem Rules.of_charge (hr : P.Rules h B a d k M Tad Tak Tkd)
    (hd : ∀ i, 0 ≤ d i) (hk : ∀ r, 0 ≤ k r) (l : ι) (hx : P.charge l ≠ 0) :
    ∃ r i, P.payer r = l ∧ 0 < k r ∧ 0 < d i := by
  unfold charge at hx
  obtain ⟨r,_,hr'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr'
  split at hi
  · rename_i he
    exact ⟨r,i,he,(hr.kd r i).inputs_pos (Or.inr rfl) (hk r) (hd i)
      (Or.inl (neg_ne_zero.mp hi))⟩
  · exact (hi rfl).elim

theorem Rules.of_birth (hr : P.Rules h B a d k M Tad Tak Tkd)
    (ha : ∀ l, 0 ≤ a l) (hd : ∀ i, 0 ≤ d i) (hk : ∀ r, 0 ≤ k r)
    (i : κ) (hx : P.birth i ≠ 0) :
    0 < P.w i ∧ ∃ l, 0 < a l ∧ ((∃ j, 0 < d j) ∨ ∃ r, 0 < k r) := by
  unfold birth at hx
  refine ⟨(hr.weight.1 i).lt_of_ne (left_ne_zero_of_mul hx).symm,?_⟩
  have hn := right_ne_zero_of_mul hx
  by_cases h : (∑ l, ∑ j, (1 + P.D l j) * P.ad l j) = 0
  · rw [h,zero_add] at hn
    obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨r,_,hr'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
    obtain ⟨ha',hk'⟩ := (hr.ak l r).inputs_pos (Or.inl rfl) (ha l) (hk r) (Or.inl hr')
    exact ⟨l,ha',Or.inr ⟨r,hk'⟩⟩
  · obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
    obtain ⟨ha',hd'⟩ := (hr.ad l j).inputs_pos (Or.inl rfl) (ha l) (hd j)
      (Or.inl (right_ne_zero_of_mul hj))
    exact ⟨l,ha',Or.inl ⟨j,hd'⟩⟩

theorem Rules.of_source (hr : P.Rules h B a d k M Tad Tak Tkd)
    (ha : ∀ l, 0 ≤ a l) (hd : ∀ i, 0 ≤ d i) (r : ν) (hx : P.source r ≠ 0) :
    P.dest = r ∧ ∃ l i, 0 < a l ∧ 0 < d i := by
  unfold source at hx
  split at hx
  · rename_i he
    obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
    exact ⟨he,l,i,(hr.ad l i).inputs_pos (Or.inl rfl) (ha l) (hd i) (Or.inr hi)⟩
  · exact (hx rfl).elim

end CrossingBook
end Glass
