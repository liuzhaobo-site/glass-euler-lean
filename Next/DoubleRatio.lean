import Next.RatioRegular

/-! §§7.3, 8.4. Sum the estimates for each cut row over the whole group.
The cardinality bound for a restricted group uses the ambient label set. -/
open Finset
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] {m n : ι → ℝ} {A B : ι → ι → GasMatrix} {K ε : ℝ}

theorem massRatio_double_bound (hm : ∀ i, 0 ≤ m i) (hA : ∀ i j, ‖A i j‖ ≤ K) :
    ‖∑ i, ∑ j, massRatio m i j • A i j‖ ≤ (∑ i, m i) * K := by
  rw [sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => massRatio_sum_bound hm (hA i) i)

theorem massRatio_double_change (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i)
    (hK : 0 ≤ K) (hA : ∀ i j, ‖A i j‖ ≤ K) (hs : (∑ i, n i) ≤ K)
    (hε : 0 ≤ ε) (hAB : ∀ i j, ‖A i j - B i j‖ ≤ ε) :
    ‖(∑ i, ∑ j, massRatio m i j • A i j) - (∑ i, ∑ j, massRatio n i j • B i j)‖ ≤
      (Fintype.card ι : ℝ) * ((3 * (Fintype.card ι : ℝ) * K) * (∑ i, |m i - n i|) + K*ε) := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
    massRatio_sum_change hm hn hK (hA i) hs hε (hAB i) i).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem group_mass_change {P : ι → Prop} [Fintype (Subtype P)]
    {g g' : Subtype P → ℝ} (hε : 0 ≤ ε) (h : ∀ i, |g i - g' i| ≤ ε) :
    (∑ i, |g i - g' i|) ≤ (Fintype.card ι : ℝ) * ε := by
  have hc : Fintype.card (Subtype P) ≤ Fintype.card ι :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hε

theorem group_mass_restriction (P : ι → Prop) [Fintype (Subtype P)]
    (hε : 0 ≤ ε) (h : ∀ i, |m i - n i| ≤ ε) :
    (∑ i : Subtype P, |m i.val - n i.val|) ≤ (Fintype.card ι : ℝ) * ε :=
  group_mass_change (P := P) (g := fun i => m i.val) (g' := fun i => n i.val)
    hε (fun i => h i.val)

end Glass
