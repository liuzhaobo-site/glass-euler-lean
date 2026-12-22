import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace Glass

variable {N : ℕ} {t x v : ℕ → ℝ}

private theorem train_drift (ht : MonotoneOn t (Set.Iic N)) (h₀ : t 0 = 0)
    (hs : ∀ k < N, |v k - 1| ≤ 1/32)
    (he : ∀ k < N, x (k+1) = x k + (t (k+1)-t k)*v k) :
    |x N - x 0 - t N| ≤ t N * (1/32) := by
  have h : |∑ k ∈ range N, ((x (k+1)-x k) - (t (k+1)-t k))| ≤
      ∑ k ∈ range N, (t (k+1)-t k) * (1/32) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    have hn := mem_range.mp hk
    have hd : 0 ≤ t (k+1)-t k :=
      sub_nonneg.mpr (ht hn.le (Nat.succ_le_of_lt hn) (Nat.le_succ k))
    rw [he k hn, add_sub_cancel_left, ← mul_sub_one, abs_mul, abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left (hs k hn) hd
  rw [sum_sub_distrib, sum_range_sub, sum_range_sub, ← sum_mul, sum_range_sub,
    h₀, sub_zero] at h
  exact h

private theorem train_margin {x₀ y u : ℝ} (hu : u ≤ 4)
    (hd : |y-x₀-u| ≤ u * (1/32)) :
    (x₀ = -1 → y ≤ u - 3/4 - 1/8) ∧ (-(1/2) ≤ x₀ → u - 3/4 + 1/8 ≤ y) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hd
  constructor
  · intro h
    linarith only [hr,hu,h]
  · intro h
    linarith only [hl,hu,h]

/-- The two margins from Figure 1 at any event, including simultaneous events. -/
theorem train_separation (ht : MonotoneOn t (Set.Iic N)) (h₀ : t 0 = 0)
    (hT : t N ≤ 4) (hs : ∀ k < N, |v k - 1| ≤ 1/32)
    (he : ∀ k < N, x (k+1) = x k + (t (k+1)-t k)*v k) :
    (x 0 = -1 → x N ≤ t N - 3/4 - 1/8) ∧
    (-(1/2) ≤ x 0 → t N - 3/4 + 1/8 ≤ x N) :=
  train_margin hT (train_drift ht h₀ hs he)

/-- Evaluate the free segment after the last event at the observation time. -/
theorem train_separation_free (ht : MonotoneOn t (Set.Iic N)) (h₀ : t 0 = 0)
    (hs : ∀ k ≤ N, |v k - 1| ≤ 1/32)
    (he : ∀ k < N, x (k+1) = x k + (t (k+1)-t k)*v k)
    {u : ℝ} (hu : u ∈ Set.Icc (t N) 4) :
    (x 0 = -1 → x N + (u-t N)*v N ≤ u - 3/4 - 1/8) ∧
    (-(1/2) ≤ x 0 → u - 3/4 + 1/8 ≤ x N + (u-t N)*v N) := by
  have h := train_drift ht h₀ (fun k hk => hs k hk.le) he
  refine train_margin hu.2 ?_
  rw [show x N + (u-t N)*v N - x 0 - u =
    (x N - x 0 - t N) + (u-t N)*(v N-1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu.1)]
  exact (add_le_add h (mul_le_mul_of_nonneg_left (hs N le_rfl)
    (sub_nonneg.mpr hu.1))).trans_eq (by ring)

end Glass
