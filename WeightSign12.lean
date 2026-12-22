import WeightFlow12
/-! Sign algebra for crossing a genuinely nonlinear front. A change
from one sign to the other is either a compressive crossing or costs
at most twice the rarefaction mesh, even for a perturbed connector. -/
noncomputable section
open Real Set
namespace Glass.MixedGrid12

def sgn (x : ℝ) : ℝ := if 0 < x then 1 else -1
def orient (d : Bool) : ℝ := if d then 1 else -1

theorem sgn_mul (x : ℝ) : sgn x*x = |x| := by
  unfold sgn
  split
  next h => simp [abs_of_pos h]
  next h => simp [abs_of_nonpos (le_of_not_gt h)]

theorem sgn_abs (x : ℝ) : sgn x* |x| = x := by
  unfold sgn
  split
  next h => simp [abs_of_pos h]
  next h => simp [abs_of_nonpos (le_of_not_gt h)]

theorem sgn_unit (x : ℝ) : |sgn x| = 1 := by unfold sgn; split <;> simp

theorem sgn_distinct {u v : ℝ} (h : ¬ (0 < u ↔ 0 < v)) :
    sgn v * sgn u = -1 ∧ |u| + |v| = |v-u| := by
  by_cases hu : 0 < u
  · have hv := le_of_not_gt (fun h' : 0 < v => h (iff_of_true hu h'))
    simp [sgn, hu,not_lt.mpr hv,abs_of_pos hu,abs_of_nonpos hv,
      abs_of_nonpos (sub_nonpos.mpr (hv.trans hu.le))]
    ring
  have hv : 0 < v := lt_of_not_ge (fun h' => h (iff_of_false hu (not_lt.mpr h')))
  simp [sgn,hu,hv,abs_of_nonpos (le_of_not_gt hu),abs_of_pos hv,
    abs_of_nonneg (sub_nonneg.mpr ((le_of_not_gt hu).trans hv.le))]
  ring

theorem side_same (d : Bool) (i : Fin 3) (v : ℝ) (hi : i ≠ 1) :
    sideDelta d i v i.castSucc = -orient d*sgn v := by
  rw [delta_same d i v hi]
  cases d <;> by_cases hv : 0 < v <;> simp [orient,sgn,hv]

theorem cross_sign {u v α δ : ℝ} {d : Bool}
    (h : ¬ (0 < u ↔ 0 < v)) (hα : 0 < α → |α| ≤ δ)
    (he : |v-(u-orient d*α)| ≤ |α| / 2) :
    |u| ≤ 2* |α| ∧ (-orient d*sgn v = -1 ∨ (|α| ≤ δ ∧ |v| ≤ 2*δ)) := by
  have hm : |orient d*α| = |α| := by cases d <;> simp [orient]
  have hsum : |u| + |v| ≤ 2* |α| := by
    rw [(sgn_distinct h).2,show v-u = (v-(u-orient d*α))-orient d*α by ring]
    apply (abs_sub _ _).trans
    linarith [abs_nonneg α]
  refine ⟨by linarith [abs_nonneg v],?_⟩
  by_cases ha : 0 < α
  · exact .inr ⟨hα ha,by linarith [hα ha,abs_nonneg u]⟩
  left
  rw [abs_of_nonpos (le_of_not_gt ha)] at he
  obtain ⟨hl,hr⟩ := abs_le.mp he
  cases d
  · simp only [orient,Bool.false_eq_true,ite_false] at hl hr
    have hv : v ≤ 0 := le_of_not_gt (fun hv =>
      h (iff_of_true (by linarith) hv))
    simp [orient,sgn,not_lt.mpr hv]
  simp only [orient,ite_true] at hl hr
  have hv : 0 < v := lt_of_not_ge (fun hv =>
    h (iff_of_false (by linarith) (not_lt.mpr hv)))
  simp [orient,sgn,hv]

end Glass.MixedGrid12

