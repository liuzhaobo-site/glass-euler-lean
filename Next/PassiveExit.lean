import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open Finset
namespace Glass

/-- A surviving acoustic label traverses an interval of length at most two
by time four, even when the initial position is the far endpoint. -/
theorem passive_exit {a b : ℝ} (h : b-a ≤ 2) {n : ℕ} (t X : ℕ → ℝ)
    (ht : StrictMonoOn t (Set.Iic n)) (h0 : t 0 = 0) (hn : t n = 4)
    (hx : X 0 ∈ Set.Icc a b) :
    ((∀ k < n, 2*(X (k+1)-X k) < -(t (k+1)-t k)) → X n < a) ∧
    ((∀ k < n, t (k+1)-t k < 2*(X (k+1)-X k)) → b < X n) := by
  have hn' : 0 < n := (ht.lt_iff_lt (Set.mem_Iic.mpr (Nat.zero_le n))
    (Set.mem_Iic.mpr le_rfl)).mp (by rw [h0,hn]; norm_num)
  have he : (range n).Nonempty := ⟨0,mem_range.mpr hn'⟩
  constructor
  · intro hv
    have hs : (∑ k ∈ range n, 2*(X (k+1)-X k)) < ∑ k ∈ range n, -(t (k+1)-t k) :=
      sum_lt_sum_of_nonempty he fun k hk => hv k (mem_range.mp hk)
    rw [← mul_sum,sum_neg_distrib,sum_range_sub,sum_range_sub,h0,hn] at hs
    linarith only [h,hx.2,hs]
  · intro hv
    have hs : (∑ k ∈ range n, (t (k+1)-t k)) < ∑ k ∈ range n, 2*(X (k+1)-X k) :=
      sum_lt_sum_of_nonempty he fun k hk => hv k (mem_range.mp hk)
    rw [← mul_sum,sum_range_sub,sum_range_sub,h0,hn] at hs
    linarith only [h,hx.1,hs]

theorem passive_exit_velocity {a b : ℝ} (h : b-a ≤ 2) {n : ℕ} (t X v : ℕ → ℝ)
    (ht : StrictMonoOn t (Set.Iic n)) (h0 : t 0 = 0) (hn : t n = 4)
    (hx : X 0 ∈ Set.Icc a b)
    (he : ∀ k < n, X (k+1) = X k + (t (k+1)-t k)*v k) :
    ((∀ k < n, v k < -(1/2)) → X n < a) ∧
    ((∀ k < n, 1/2 < v k) → b < X n) := by
  have hd (k : ℕ) (hk : k < n) : 0 < t (k+1)-t k :=
    sub_pos.mpr (ht (Set.mem_Iic.mpr hk.le) (Set.mem_Iic.mpr hk) (Nat.lt_succ_self k))
  obtain ⟨hl,hr⟩ := passive_exit h t X ht h0 hn hx
  constructor
  · intro hv
    apply hl
    intro k hk
    rw [he k hk]
    linarith only [mul_lt_mul_of_pos_left (hv k hk) (hd k hk)]
  · intro hv
    apply hr
    intro k hk
    rw [he k hk]
    linarith only [mul_lt_mul_of_pos_left (hv k hk) (hd k hk)]

/-- The trajectory convention evaluates each affine segment at both of
its endpoints, so the same label continues through every meeting. -/
theorem passive_exit_affine {a b : ℝ} (h : b-a ≤ 2) {n : ℕ} (t : ℕ → ℝ)
    (X : ℝ → ℝ) (v : ℕ → ℝ) (ht : StrictMonoOn t (Set.Iic n)) (h0 : t 0 = 0)
    (hn : t n = 4) (hx : X 0 ∈ Set.Icc a b)
    (he : ∀ k < n, ∀ u ∈ Set.Icc (t k) (t (k+1)), X u = X (t k) + (u-t k)*v k) :
    ((∀ k < n, v k < -(1/2)) → X 4 < a) ∧
    ((∀ k < n, 1/2 < v k) → b < X 4) := by
  have hs := passive_exit_velocity h t (fun k => X (t k)) v ht h0 hn
    (by simpa only [h0] using hx) (fun k hk => he k hk _ ⟨(ht (Set.mem_Iic.mpr hk.le)
      (Set.mem_Iic.mpr hk) (Nat.lt_succ_self k)).le,le_rfl⟩)
  simpa only [hn] using hs

end Glass
