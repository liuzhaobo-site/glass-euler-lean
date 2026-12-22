import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Glass

/-- The pair count through the next interaction only needs control of
the previous births. Thus the new mass never exceeds the initial moving
mass, even if that initial mass is zero. No upper bound on Q 0 is needed. -/
theorem mass_closure {A V C : ℝ} (N : ℕ) (B Q : ℕ → ℝ)
    (ha : 0 ≤ A) (hv : A ≤ V) (hc : 0 ≤ C) (hs : 8*C*V ≤ 1)
    (hz : B 0 = 0) (hn : ∀ n ≤ N, 0 ≤ B n) (hb : ∀ n ≤ N, B n ≤ C*Q n)
    (hq : ∀ n < N, Q (n+1) ≤ 2*(A+B n)*(V+B n)) :
    ∀ n ≤ N, B n ≤ 8*C*A*V ∧ B n ≤ A ∧ (0 < n → Q n ≤ 8*A*V) := by
  have hV := ha.trans hv
  have hbound : 8*C*A*V ≤ A := by
    calc
      _ = (8*C*V)*A := by ring
      _ ≤ 1*A := mul_le_mul_of_nonneg_right hs ha
      _ = A := one_mul A
  intro n
  induction n with
  | zero =>
    intro _
    rw [hz]
    exact ⟨mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc) ha) hV,
      ha, fun h => (Nat.lt_irrefl 0 h).elim⟩
  | succ n ih =>
    intro h
    have hn' := Nat.le_of_succ_le h
    have hm := (ih hn').2.1
    have hpair : Q (n+1) ≤ 8*A*V := by
      calc
        _ ≤ 2*(A+B n)*(V+B n) := hq n h
        _ ≤ 2*(A+A)*(V+V) := mul_le_mul
          (mul_le_mul_of_nonneg_left (add_le_add_right hm A) zero_le_two)
          (add_le_add_right (hm.trans hv) V) (add_nonneg hV (hn n hn'))
          (mul_nonneg zero_le_two (add_nonneg ha ha))
        _ = _ := by ring
    have hnew : B (n+1) ≤ 8*C*A*V :=
      ((hb (n+1) h).trans (mul_le_mul_of_nonneg_left hpair hc)).trans_eq (by ring)
    exact ⟨hnew,hnew.trans hbound,fun _ => hpair⟩

end Glass
