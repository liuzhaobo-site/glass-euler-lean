import Paper.Sections.AllocationTrial

/-! §8.5. Before a principal d reaches a point, the total driving rate
of the ordinary d and stationary labels is bounded by their densities. -/
namespace Glass.CrossingBook
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {h B A : ℝ}
    {P : CrossingBook ι κ ν} {a : ι → ℝ} {d : κ → ℝ} {k : ν → ℝ}
    {M : Labels ι κ ν → GasMatrix} {Tad : ι → κ → GasMatrix}
    {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}

theorem Rules.early_abs_cost (hr : P.Rules h B a d k M Tad Tak Tkd)
    (hh : 0 < h) (hB : 0 ≤ B) (ha : ∀ l, 0 ≤ a l) (hd : ∀ i, 0 ≤ d i)
    (hk : ∀ r, 0 ≤ k r) (J : Finset κ) (hJ : ∀ i ∉ J, d i = 0)
    (hA : 0 ≤ A) (h₁ : (∑ l, a l) ≤ A) (h₂ : (∑ i, d i) ≤ A) :
    (∑ i ∈ J, |P.rate (ld i)|) + (∑ r, |P.rate (lk r)|) ≤
      2*spendCoeff h B * A * ((∑ i ∈ J, d i) + ∑ r, k r) := by
  have hcost := hr.costCell.cost hh hB ha hd hk
  have he : (∑ i ∈ J, d i) = ∑ i, d i :=
    Finset.sum_subset J.subset_univ fun i _ hi => hJ i hi
  have hJ' : (∑ i ∈ J, |P.rate (ld i)|) ≤ ∑ i, |P.rate (ld i)| :=
    Finset.sum_le_sum_of_subset_of_nonneg J.subset_univ fun _ _ _ => abs_nonneg _
  have htot : (∑ i ∈ J, |P.rate (ld i)|) + (∑ r, |P.rate (lk r)|) ≤
      ∑ n, |P.rate n| := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    exact add_le_add (hJ'.trans (le_add_of_nonneg_left
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))) le_rfl
  have hd' : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ => hd i
  have hk' : 0 ≤ ∑ r, k r := Finset.sum_nonneg fun r _ => hk r
  have hc : 0 ≤ spendCoeff h B := by unfold spendCoeff; positivity
  rw [he]
  apply (htot.trans hcost).trans
  rw [show 2*spendCoeff h B * A * ((∑ i, d i) + ∑ r, k r) =
      spendCoeff h B * (2*A*((∑ i, d i) + ∑ r, k r)) by ring]
  apply mul_le_mul_of_nonneg_left _ hc
  linarith only [mul_le_mul_of_nonneg_right h₁ hd',mul_le_mul_of_nonneg_right h₁ hk',
    mul_le_mul_of_nonneg_left h₂ hk',mul_nonneg hA hd']

theorem Rules.early_cost (hr : P.Rules h B a d k M Tad Tak Tkd)
    (hh : 0 < h) (hB : 0 ≤ B) (ha : ∀ l, 0 ≤ a l) (hd : ∀ i, 0 ≤ d i)
    (hk : ∀ r, 0 ≤ k r) (J : Finset κ) (hJ : ∀ i ∉ J, d i = 0)
    (hA : 0 ≤ A) (h₁ : (∑ l, a l) ≤ A) (h₂ : (∑ i, d i) ≤ A) :
    (∑ i ∈ J, P.rate (ld i)) + (∑ r, P.rate (lk r)) ≤
      2*spendCoeff h B * A * ((∑ i ∈ J, d i) + ∑ r, k r) := by
  refine le_trans ?_ (hr.early_abs_cost hh hB ha hd hk J hJ hA h₁ h₂)
  exact add_le_add (Finset.sum_le_sum fun _ _ => le_abs_self _)
    (Finset.sum_le_sum fun _ _ => le_abs_self _)

end Glass.CrossingBook
