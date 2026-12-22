import Paper.Sections.Allocation
import Paper.Basic.Shock
import Paper.Sections.LeafShape
import Paper.Sections.OverlapDensity

/-! Lower bound for the contribution of a designated a,d crossing to its
stationary cell. The inequality is derived from the linear system, including
the derivative of the entropy jump at the instantaneous d mass. -/
noncomputable section
open Set MeasureTheory Real
namespace Glass
variable {γ h A e u v ma md p q y : ℝ}

def birthCoeff (γ h A e : ℝ) := shockCoeff γ / 4 * e^4 * (A/(12*h))

theorem birthCoeff_pos (hg : 1 < γ) (hh : 0 < h) (hA : 0 < A) (he : 0 < e) :
    0 < birthCoeff γ h A e := by
  have := shockCoeff_pos hg
  unfold birthCoeff
  positivity

/-- z is the magnitude of the bracket. L is the entropy component of L_l. -/
def DesignatedRow (γ h A ma md p q y : ℝ) : Prop :=
  ∃ a b L z f : ℝ, NearCrossing h a b (L + deriv (jump γ) md) (-1) ∧
    0 ≤ L ∧ A * ((ma*p)*(md*q)) ≤ z ∧
    crossingEq a b (L + deriv (jump γ) md) (-1) (-z) 0 f y

theorem designated_row_lower (hg : 1 < γ) (hA : 0 < A) (he : 0 < e)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : e*u ≤ ma) (hd : e*v ≤ md) (hd' : md ≤ 1/2)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hrow : DesignatedRow γ h A ma md p q y) :
    birthCoeff γ h A e * v^3 * u * (p*q) ≤ y := by
  obtain ⟨a,b,L,z,f,hc,hL,hz,hf⟩ := hrow
  have hh := hc.pos
  have hma : 0 ≤ ma := le_trans (by positivity) ha
  have hmd : 0 ≤ md := le_trans (by positivity) hd
  have hz₀ : 0 ≤ z := le_trans (by positivity) hz
  have hf₀ : z/(12*h) ≤ f :=
    (hc.estimate hz₀ (u := 0) (v := 0) (by rw [abs_zero]; positivity) (by rw [abs_zero]; positivity) (by simpa using hf)).1
  have hf' : 0 ≤ f := le_trans (by positivity) hf₀
  have hg' := shockCoeff_pos hg
  rw [hf.stationary]
  calc
    _ = shockCoeff γ/4*(e*v)^2 * (A * ((e*u*p)*(e*v*q))/(12*h)) := by
      unfold birthCoeff
      ring
    _ ≤ shockCoeff γ/4*md^2 * (A * ((ma*p)*(md*q))/(12*h)) := by gcongr
    _ ≤ (L + deriv (jump γ) md) * f := by
      apply mul_le_mul _ _ (by positivity) (add_nonneg hL
        (le_trans (by positivity) (jump_deriv_bounds hg hmd hd').1))
      · exact (jump_deriv_bounds hg hmd hd').1.trans (le_add_of_nonneg_left hL)
      · exact (div_le_div_of_nonneg_right hz (by positivity)).trans hf₀

variable {φ : ℝ → ℝ} {r s X Y : ℝ}

theorem designated_space (hg : 1 < γ) (hA : 0 < A) (he : 0 < e)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : e*u ≤ ma) (hd : e*v ≤ md) (hd' : md ≤ 1/2)
    (hφ : IsLeafKernel φ) (hr : 0 < r) (hs : 0 < s)
    {F : ℝ → ℝ} (hF : Integrable F)
    (hrow : ∀ᵐ x, 0 ≤ F x ∧
      (leafShape φ r (x-X) * leafShape φ s (x-Y) ≠ 0 →
       DesignatedRow γ h A ma md (leafShape φ r (x-X)) (leafShape φ s (x-Y)) (F x))) :
    birthCoeff γ h A e * v^3 * u *
      (∫ x : ℝ, leafShape φ r (x-X) * leafShape φ s (x-Y)) ≤ ∫ x, F x := by
  rw [← integral_const_mul]
  refine integral_mono_ae ((overlapDensity_integrand (leafShape_smooth hφ r).continuous
    (leafShape_compact hφ hr) (leafShape_smooth hφ s).continuous X Y).const_mul _) hF ?_
  filter_upwards [hrow] with x hx
  by_cases hz : leafShape φ r (x-X) * leafShape φ s (x-Y) = 0
  · simpa only [hz,mul_zero] using hx.1
  exact designated_row_lower hg hA he hu hv ha hd hd' (leafShape_nonneg hφ hr _)
    (leafShape_nonneg hφ hs _) (hx.2 hz)

end Glass

