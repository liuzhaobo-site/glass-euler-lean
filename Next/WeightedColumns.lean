import Next.DoubleRatio

/-! §§7.2, 8.4. At a fixed mesh the constants for the ordinary
and cut-weighted sums are uniform over all finite groups of labels. -/
open Finset Set
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [Fintype ι] {p m n : ι → ℝ} {L K d : ℝ}

theorem weighted_columns_change {A B : ι → GasMatrix}
    (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) (_hm : ∀ i, m i ∈ Icc (0:ℝ) 1)
    (hn : ∀ i, n i ∈ Icc (0:ℝ) 1) (hmn : ∀ i, |m i - n i| ≤ d)
    (hA : ∀ i, ‖A i‖ ≤ K) (hAB : ∀ i, ‖A i - B i‖ ≤ K*d) :
    ‖(∑ i, (m i * p i) • A i) - (∑ i, (n i * p i) • B i)‖ ≤
      (Fintype.card ι : ℝ) * (2*K) * d := by
  -- Split at (n i * p i) • A i, so only the second mass needs an upper bound.
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _i : ι, 2*K*d := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      refine (norm_sub_le_norm_sub_add_norm_sub _ ((n i * p i) • A i) _).trans ?_
      rw [← sub_smul,← smul_sub,← sub_mul,norm_smul,norm_smul,Real.norm_eq_abs,
        Real.norm_of_nonneg (mul_nonneg (hn i).1 (hp i).1),abs_mul,abs_of_nonneg (hp i).1]
      have h₁ := mul_le_of_le_one_right (abs_nonneg (m i - n i)) (hp i).2
      have h₂ := (mul_le_of_le_one_right (hn i).1 (hp i).2).trans (hn i).2
      have ha := (mul_le_mul_of_nonneg_left (hA i)
        (mul_nonneg (abs_nonneg (m i - n i)) (hp i).1)).trans
        (mul_le_mul_of_nonneg_right (h₁.trans (hmn i)) hK)
      have hb := (mul_le_mul_of_nonneg_left (hAB i) (mul_nonneg (hn i).1 (hp i).1)).trans
        (mul_le_mul_of_nonneg_right h₂ (mul_nonneg hK hd))
      exact (add_le_add ha hb).trans_eq (by ring)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]

private theorem ratio_data (hL : (Fintype.card ι : ℝ) ≤ L) (hK : 1 ≤ K) (hd : 0 ≤ d)
    (hn : ∀ i, n i ∈ Icc (0:ℝ) 1) (hmn : ∀ i, |m i - n i| ≤ d) :
    (∑ i, n i) ≤ K+L ∧
      (3*(Fintype.card ι : ℝ)*(K+L))*(∑ i, |m i-n i|) + (K+L)*(K*d) ≤
        (3*L*(K+L)*L + (K+L)*K)*d := by
  have hK₀ := zero_le_one.trans hK
  have hL₀ : 0 ≤ L := (Nat.cast_nonneg _).trans hL
  have hs : (∑ i, |m i-n i|) ≤ L*d := by
    refine (sum_le_sum (fun i _ => hmn i)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hL hd
  constructor
  · refine (sum_le_sum (fun i _ => (hn i).2)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact hL.trans (le_add_of_nonneg_left hK₀)
  · have hc := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL (show (0:ℝ) ≤ 3 by norm_num)) (add_nonneg hK₀ hL₀)
    exact (add_le_add (mul_le_mul hc hs (by positivity) (by positivity))
      (le_refl ((K+L)*(K*d)))).trans_eq (by ring)

theorem massRatio_sum_lip {A B : ι → GasMatrix}
    (hL : (Fintype.card ι : ℝ) ≤ L) (hK : 1 ≤ K) (hd : 0 ≤ d)
    (hm : ∀ i, m i ∈ Icc (0:ℝ) 1) (hn : ∀ i, n i ∈ Icc (0:ℝ) 1)
    (hmn : ∀ i, |m i-n i| ≤ d) (hA : ∀ i, ‖A i‖ ≤ K)
    (hAB : ∀ i, ‖A i-B i‖ ≤ K*d) (l : ι) :
    ‖(∑ i, massRatio m l i • A i) - (∑ i, massRatio n l i • B i)‖ ≤
      (3*L*(K+L)*L + (K+L)*K)*d := by
  have hL₀ : 0 ≤ L := (Nat.cast_nonneg _).trans hL
  obtain ⟨hs,hc⟩ := ratio_data hL hK hd hn hmn
  exact (massRatio_sum_change (fun i => (hm i).1) (fun i => (hn i).1)
    (add_nonneg (zero_le_one.trans hK) hL₀) (fun i => (hA i).trans (le_add_of_nonneg_right hL₀))
    hs (mul_nonneg (zero_le_one.trans hK) hd) hAB l).trans hc

theorem massRatio_double_lip {A B : ι → ι → GasMatrix}
    (hL : (Fintype.card ι : ℝ) ≤ L) (hK : 1 ≤ K) (hd : 0 ≤ d)
    (hm : ∀ i, m i ∈ Icc (0:ℝ) 1) (hn : ∀ i, n i ∈ Icc (0:ℝ) 1)
    (hmn : ∀ i, |m i-n i| ≤ d) (hA : ∀ i j, ‖A i j‖ ≤ K)
    (hAB : ∀ i j, ‖A i j-B i j‖ ≤ K*d) :
    ‖(∑ i, ∑ j, massRatio m i j • A i j) - (∑ i, ∑ j, massRatio n i j • B i j)‖ ≤
      L*(3*L*(K+L)*L + (K+L)*K)*d := by
  have hK₀ := zero_le_one.trans hK
  have hL₀ : 0 ≤ L := (Nat.cast_nonneg _).trans hL
  obtain ⟨hs,hc⟩ := ratio_data hL hK hd hn hmn
  refine (massRatio_double_change (fun i => (hm i).1) (fun i => (hn i).1)
    (add_nonneg hK₀ hL₀) (fun i j => (hA i j).trans (le_add_of_nonneg_right hL₀))
    hs (mul_nonneg hK₀ hd) hAB).trans ?_
  rw [mul_assoc L]
  exact mul_le_mul hL hc (by positivity) hL₀

end Glass
