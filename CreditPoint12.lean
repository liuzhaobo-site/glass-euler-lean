import Window12

/-! Weighted absolute stationary rates. The designated part tests a
second acoustic density built from the target caps. The two lower-order
terms test the time-independent contact credits. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {h C E T : ℝ} {a B : ι → ℝ} {d : κ → ℝ} {k W R : ν → ℝ}
    {Q : JointBook ι κ ν} {M : Labels ι κ ν → GasMatrix}
    {Tad : ι → κ → GasMatrix} {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}

private theorem sum_credit {f : ν → ι → ℝ} (hw : ∀ r, 0 ≤ W r)
    (hf : ∀ r l, W r*|f r l| ≤ C*(R r*a l)) :
    (∑ r, W r*|∑ l, f r l|) ≤ C*((∑ r, R r)*(∑ l, a l)) := by
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hw r)).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => hf r l

set_option maxHeartbeats 350000 in
theorem credit_point (hr : Q.JointRules h T a d k M Tad Tak Tkd)
    (hh : 0 < h) (hT : 0 ≤ T) (ha : ∀ l, 0 ≤ a l) (hd : ∀ i, 0 ≤ d i)
    (hk : ∀ r, 0 ≤ k r) (hw : ∀ r, 0 ≤ W r) (hR : ∀ r, W r*k r ≤ R r)
    (hy : ∀ l i, W Q.dest*|Q.yad l i| ≤ C*(a l*d i) + E*(B l*d i)) :
    (∑ r, W r * |Q.jointRate (lk r)|) ≤
      C*((∑ l, a l)*(∑ i, d i)) + E*((∑ l, B l)*(∑ i, d i)) +
      36*T*((∑ r, R r)*(∑ l, a l)) + 36*T*((∑ r, R r)*(∑ i, d i)) := by
  have hak (r : ν) (l : ι) : W r*|Q.yak l r| ≤ 36*T*(R r*a l) := by
    refine (mul_le_mul_of_nonneg_left
      ((hr.ak l r).stationary_bound hh hT (Or.inl rfl) (ha l) (hk r)) (hw r)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hR r) (ha l)) (by positivity : 0 ≤ 36*T))
    ring
  have hkd (r : ν) (i : κ) : W r*|Q.ykd r i| ≤ 36*T*(R r*d i) := by
    refine (mul_le_mul_of_nonneg_left
      ((hr.kd r i).stationary_bound hh hT (Or.inr rfl) (hk r) (hd i)) (hw r)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hR r) (hd i)) (by positivity : 0 ≤ 36*T))
    ring
  calc
    _ ≤ ∑ r, (W r*|(if Q.dest = r then ∑ l, ∑ i, Q.yad l i else 0)| +
          W r*|∑ l, Q.yak l r| + W r*|∑ i, Q.ykd r i|) := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Q.stationary,← mul_add,← mul_add]
      exact mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) (hw r)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
      refine add_le_add (add_le_add ?_ (sum_credit (f := fun r l => Q.yak l r) hw hak))
        (sum_credit hw hkd)
      simp only [apply_ite abs,abs_zero,mul_ite,mul_zero,Finset.sum_ite_eq,
        Finset.mem_univ,ite_true]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hw _)).trans ?_
      rw [Finset.mul_sum]
      refine le_trans (b := ∑ l, ∑ i, (C*(a l*d i) + E*(B l*d i))) ?_ ?_
      · refine Finset.sum_le_sum fun l _ => ?_
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hw _)).trans ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => hy l i
      exact le_of_eq (by simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul])

end Glass.Reverse12.Weighted
