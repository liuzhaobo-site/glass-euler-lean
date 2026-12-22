import Next.TiltRiemann
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Glass.Tilt

/-- The two characteristic cancellations recover the physical acoustic equations. -/
theorem recover_sound {c Px Pt vx vt : ℝ} (hc : 0 < c)
    (hp : (vx + 1/c*vt) + 1*(Px + 1/c*Pt)/c = 0)
    (hm : (vx + (-1)/c*vt) + (-1)*(Px + (-1)/c*Pt)/c = 0) :
    Px = -vt ∧ vx = -Pt/c^2 := by
  have hdiff : (Px + vt) * c = 0 := by
    have hp' := hp
    field_simp at hp' hm
    linarith only [hp', hm]
  have hpx : Px = -vt := by
    linarith only [(mul_eq_zero.mp hdiff).resolve_right hc.ne']
  have hbase := tilt_cancel (ε := 1) (Pt := Pt) (vx := -Pt/c^2) hc (Or.inr rfl) hpx rfl
  exact ⟨hpx, by linarith only [hp, hbase]⟩

end Glass.Tilt
