import Next.PassiveSlice

namespace Glass

/-- Encode the location of a front for a tail sum observed at nonnegative
normalized coordinates. A front strictly to the left stays outside [-1,1]. -/
noncomputable def windowPosition (L x : ℝ) := if x < 0 then x/L-1 else x/L

theorem windowPosition_le {L : ℝ} (hL : 0 < L) (x : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    windowPosition L x ≤ z ↔ x ≤ L*z := by
  unfold windowPosition
  split
  · rename_i hx
    exact iff_of_true ((sub_le_self _ zero_le_one).trans
      ((div_neg_of_neg_of_pos hx hL).le.trans hz)) (hx.le.trans (mul_nonneg hL.le hz))
  rw [div_le_iff₀ hL,mul_comm z]

/-- The true trajectory forces exit. The single segment below records
only this exit for the tail estimate. Its velocity need not agree with
the velocity of a transformed physical front. -/
theorem window_flight {L x : ℝ} (hL : 0 < L) (h : L ≤ 2) {d : Bool}
    (hf : DirectFlight 0 L x d) : DirectFlight (-1) 1 (windowPosition L x) d := by
  have hx := hf.outside (by rwa [sub_zero])
  let a : ℝ := if d then -1 else 1
  let y := windowPosition L x
  have ha : a ∈ Set.Icc (-1) 1 := by cases d <;> norm_num [a]
  have hv : if d then 1/2 < (y-a)/4 else (y-a)/4 < -(1/2) := by
    cases d
    · change x < 0 at hx
      change (windowPosition L x - 1)/4 < -(1/2)
      rw [windowPosition,ite_eq_left hx]
      linarith only [div_neg_of_neg_of_pos hx hL]
    · change L < x at hx
      change 1/2 < (windowPosition L x - (-1))/4
      rw [windowPosition,ite_eq_right (hL.trans hx).not_gt]
      have hy : 1 < x/L := (lt_div_iff₀ hL).mpr (by rwa [one_mul])
      linarith only [hy]
  refine ⟨1,(fun k => if k = 0 then 0 else 4),(fun k => if k = 0 then a else y),
    (fun _ => (y-a)/4),?_,rfl,rfl,ha,rfl,?_,fun _ _ => hv⟩
  · intro i _ k hk hik
    have hk' := Set.mem_Iic.mp hk
    have hi : i = 0 := by omega
    have hk₁ : k = 1 := by omega
    rw [hi,hk₁]
    norm_num
  · intro k hk
    have hk₀ : k = 0 := by omega
    rw [hk₀]
    norm_num
    ring

end Glass
