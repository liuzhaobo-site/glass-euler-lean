import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Size and stability of the change of characteristic label in the derivative. -/
namespace Glass.Tilt

private theorem ratio_div {M b c : ℝ} (hb : b ∈ Set.Icc (1/2 : ℝ) (3/2))
    (hc : |c| ≤ M) : |c/b| ≤ 2*M := by
  have hM := (abs_nonneg c).trans hc
  have hpos := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hb.1
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc
    |c| ≤ M := hc
    _ = 2*M*(1/2) := by ring
    _ ≤ 2*M*b := mul_le_mul_of_nonneg_left hb.1 (mul_nonneg (by norm_num) hM)

theorem ratio_size {M a b c : ℝ} (ha : a ∈ Set.Icc (1/2 : ℝ) (3/2))
    (hb : b ∈ Set.Icc (1/2 : ℝ) (3/2)) (hc : |c| ≤ M) :
    |c/b*a| ≤ 3*M := by
  have hM := (abs_nonneg c).trans hc
  have ha₀ := le_trans (by norm_num : (0:ℝ) ≤ 1/2) ha.1
  rw [abs_mul, abs_of_nonneg ha₀]
  exact (mul_le_mul (ratio_div hb hc) ha.2 ha₀
    (mul_nonneg (by norm_num) hM)).trans_eq (by ring)

theorem ratio_distance {M a b c a' b' c' D : ℝ}
    (ha : a ∈ Set.Icc (1/2 : ℝ) (3/2)) (hb : b ∈ Set.Icc (1/2 : ℝ) (3/2))
    (hc : |c| ≤ M) (ha' : a' ∈ Set.Icc (1/2 : ℝ) (3/2))
    (hb' : b' ∈ Set.Icc (1/2 : ℝ) (3/2)) (hc' : |c'| ≤ M)
    (h1 : |a-a'| ≤ D) (h2 : |b-b'| ≤ D) (h3 : |c-c'| ≤ D) :
    |c/b*a-c'/b'*a'| ≤ (8*M+3)*D := by
  have hM := (abs_nonneg c).trans hc
  have h₀ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hb.1
  have h₀' := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hb'.1
  have hA : |c'/b*(a-a')| ≤ 2*M*D := by
    rw [abs_mul]
    exact mul_le_mul (ratio_div hb hc') h1 (abs_nonneg _) (mul_nonneg (by norm_num) hM)
  have hB : |(c'/b'*a')/b*(b'-b)| ≤ 2*(3*M)*D := by
    rw [abs_mul, abs_sub_comm b' b]
    exact mul_le_mul (ratio_div hb (ratio_size ha' hb' hc')) h2 (abs_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hM))
  rw [show c/b*a-c'/b'*a' = (c-c')/b*a + c'/b*(a-a') + (c'/b'*a')/b*(b'-b) by
    field_simp
    ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans
    (add_le_add (ratio_size ha hb h3) hA)) hB).trans_eq
  ring

end Glass.Tilt
