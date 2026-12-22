import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Glass.Tilt

/-- Two label increments give the same spatial increment. Transfer their
linearization errors to the change of label and the other family's value. -/
theorem cross_remainder {a b c dx dz u v M E : ℝ} (hb : 1/2 ≤ b) (hc : |c| ≤ M)
    (hu : |v| ≤ 3*|u|) (hi : |dx - a*u| ≤ E*|u|) (hj : |dx - b*v| ≤ E*|v|)
    (hk : |dz - c*v| ≤ E*|v|) (he : 0 ≤ E) :
    |v-a/b*u| ≤ 8*E*|u| ∧ |dz-c/b*a*u| ≤ (3+8*M)*E*|u| := by
  have hb' : 0 < b := by linarith only [hb]
  have hev := mul_le_mul_of_nonneg_left hu he
  have hv : |v-a/b*u| ≤ 8*E*|u| := by
    have hid : v-a/b*u = ((dx-a*u)-(dx-b*v))/b := by
      field_simp
      ring
    rw [hid, abs_div, abs_of_pos hb', div_le_iff₀ hb']
    have hsub := (abs_sub (dx-a*u) (dx-b*v)).trans (add_le_add hi hj)
    have hscale := mul_le_mul_of_nonneg_left hb (mul_nonneg he (abs_nonneg u))
    linarith only [hsub, hev, hscale]
  refine ⟨hv, ?_⟩
  have hid : dz-c/b*a*u = (dz-c*v) + c*(v-a/b*u) := by
    field_simp
    ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hprod := mul_le_mul hc hv (abs_nonneg _) ((abs_nonneg c).trans hc)
  linarith only [hprod, hk, hev]

end Glass.Tilt
