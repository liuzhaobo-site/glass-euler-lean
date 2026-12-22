import TangentCross12
open Real
noncomputable section
namespace Glass.Interaction12

theorem crossingShift_convex {s v u ξ ζ : ℝ} (h : v < s) :
    crossingShift s v u ξ ζ = ((u-v)/(s-v))*ξ + ((s-u)/(s-v))*ζ := by
  unfold crossingShift
  field_simp [sub_ne_zero.mpr h.ne']
  ring

/-- When the merged speed is between the two input speeds, the outgoing
shift is a convex combination even for arbitrarily small speed gaps. -/
theorem crossingShift_between {s v u ξ ζ : ℝ} (h : v < s) (hu : v ≤ u ∧ u ≤ s) :
    |crossingShift s v u ξ ζ| ≤ ((u-v)/(s-v))*|ξ| + ((s-u)/(s-v))*|ζ| := by
  rw [crossingShift_convex h]
  refine (abs_add_le _ _).trans_eq ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr h.le)),
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr h.le))]

/-- The two incoming masses control the weighted displacement of the
merged front under quantitative bounds on the two speed fractions. -/
theorem merge_tangent {s v u ξ ζ a b A e : ℝ} (h : v < s) (hu : v ≤ u ∧ u ≤ s)
    (hA : 0 ≤ A) (ha : A*((u-v)/(s-v)) ≤ a+e)
    (hb : A*((s-u)/(s-v)) ≤ b+e) :
    A*|crossingShift s v u ξ ζ| ≤ a*|ξ|+b*|ζ|+e*(|ξ|+|ζ|) := by
  have h₁ := mul_le_mul_of_nonneg_left (crossingShift_between (ξ := ξ) (ζ := ζ) h hu) hA
  have h₂ := mul_le_mul_of_nonneg_right ha (abs_nonneg ξ)
  have h₃ := mul_le_mul_of_nonneg_right hb (abs_nonneg ζ)
  nlinarith only [h₁,h₂,h₃]

theorem merge_tangent_exact {s v ξ ζ a b : ℝ} (h : v < s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hMass : 0 < a+b) :
    let u := (a*s+b*v)/(a+b)
    (a+b)*|crossingShift s v u ξ ζ| ≤ a*|ξ|+b*|ζ| := by
  intro u
  have h₁ : v ≤ u := by
    apply (le_div_iff₀ hMass).mpr
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr h.le)]
  have h₂ : u ≤ s := by
    apply (div_le_iff₀ hMass).mpr
    nlinarith only [mul_nonneg hb (sub_nonneg.mpr h.le)]
  have ha' : (a+b)*((u-v)/(s-v)) = a := by
    dsimp [u]; field_simp [hMass.ne',sub_ne_zero.mpr h.ne']; ring
  have hb' : (a+b)*((s-u)/(s-v)) = b := by
    dsimp [u]; field_simp [hMass.ne',sub_ne_zero.mpr h.ne']; ring
  simpa using (merge_tangent (ξ := ξ) (ζ := ζ) h ⟨h₁,h₂⟩ hMass.le
    (ha'.le.trans (by simp : a ≤ a+0)) (hb'.le.trans (by simp : b ≤ b+0)))
end Glass.Interaction12

