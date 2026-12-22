import Next.PaymentRatio
import Paper.Sections.MassRatio

/-! §§7.3, 8.4. The weighted sum in the cut payment is stable across
vanishing group masses, with no lower bound on a denominator. -/
open Finset
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] {m n : ι → ℝ} {D E : ι → GasMatrix} {B ε : ℝ}

theorem massRatio_sum (hm : ∀ i, 0 ≤ m i) (l : ι) :
    ∑ i, massRatio m l i = m l := by
  by_cases h : (∑ i, m i) = 0
  · have hl := single_le_sum (f := m) (fun i _ => hm i) (mem_univ l)
    exact (sum_eq_zero (fun i _ => massRatio_zero h l i)).trans
      (le_antisymm (hm l) (hl.trans_eq h))
  unfold massRatio
  rw [← sum_div,← mul_sum,mul_div_cancel_right₀ _ h]

theorem massRatio_sum_bound (hm : ∀ i, 0 ≤ m i) (hD : ∀ i, ‖D i‖ ≤ B) (l : ι) :
    ‖∑ i, massRatio m l i • D i‖ ≤ m l * B := by
  calc
    _ ≤ ∑ i, massRatio m l i * B := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      have h : 0 ≤ massRatio m l i :=
        div_nonneg (mul_nonneg (hm l) (hm i)) (sum_nonneg fun k _ => hm k)
      rw [norm_smul,Real.norm_of_nonneg h]
      exact mul_le_mul_of_nonneg_left (hD i) h
    _ = _ := by rw [← sum_mul,massRatio_sum hm]

theorem massRatio_sum_change (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i)
    (hB : 0 ≤ B) (hD : ∀ i, ‖D i‖ ≤ B) (hs : (∑ i, n i) ≤ B)
    (hε : 0 ≤ ε) (hDE : ∀ i, ‖D i - E i‖ ≤ ε) (l : ι) :
    ‖(∑ i, massRatio m l i • D i) - (∑ i, massRatio n l i • E i)‖ ≤
      (3 * (Fintype.card ι : ℝ) * B) * (∑ i, |m i - n i|) + B * ε := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ i, massRatio n l i • D i) _).trans
    (add_le_add ?_ ?_)
  · rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ _i : ι, (3 * ∑ j, |m j - n j|) * B := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        rw [← sub_smul,norm_smul,Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hD i) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (mass_ratio_lip hm hn l i) hB)
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring
  · simp only [← sum_sub_distrib,← smul_sub]
    have hl := single_le_sum (f := n) (fun i _ => hn i) (mem_univ l)
    exact (massRatio_sum_bound (D := fun i => D i - E i) hn hDE l).trans
      (mul_le_mul_of_nonneg_right (hl.trans hs) hε)

end Glass
