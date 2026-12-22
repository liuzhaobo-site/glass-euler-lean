import MergeFraction12
open Real
noncomputable section
namespace Glass.Interaction12

/-- Allow the actual outgoing strength to differ from the sum by an
interaction product. The speed fractions can already be those of the
actual outgoing front. -/
theorem merge_shift_actual_mass {a b A s v u ξ ζ k C D : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hk : 0 < k)
    (hm : |A-(a+b)| ≤ D*a*b)
    (hX : |(u-v)-k*a| ≤ C*a*(a+b)) (hY : |(s-u)-k*b| ≤ C*b*(a+b))
    (hgap : k*(a+b)/2 ≤ s-v) (hu : v ≤ u ∧ u ≤ s) :
    A*|crossingShift s v u ξ ζ| ≤ a*|ξ|+b*|ζ|+(4*C/k+D)*a*b*(|ξ|+|ζ|) := by
  have hsv : 0 < s-v := lt_of_lt_of_le (by positivity) hgap
  have h' : (u-v)+(s-u) = s-v := by ring
  have hF := merge_fraction_error ha hb hC hk hX hY (by rwa [h'])
  rw [h'] at hF
  let p := (u-v)/(s-v)
  let q := (s-u)/(s-v)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hu.1) hsv.le
  have hp' : p ≤ 1 := (div_le_one hsv).mpr (by linarith [hu.2])
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hu.2) hsv.le
  have hq' : q ≤ 1 := (div_le_one hsv).mpr (by linarith [hu.1])
  have hM := (abs_le.mp hm).2
  have hp'' : A*p ≤ a+(4*C/k+D)*a*b := by
    have h := mul_le_mul_of_nonneg_right hM hp
    have hh := mul_le_mul_of_nonneg_left hp' (show 0 ≤ D*a*b by positivity)
    have hx : (a+b)*p-a ≤ (4*C/k)*a*b := (abs_le.mp hF.1).2
    nlinarith only [h,hh,hx]
  have hq'' : A*q ≤ b+(4*C/k+D)*a*b := by
    have h := mul_le_mul_of_nonneg_right hM hq
    have hh := mul_le_mul_of_nonneg_left hq' (show 0 ≤ D*a*b by positivity)
    have hy : (a+b)*q-b ≤ (4*C/k)*a*b := (abs_le.mp hF.2).2
    nlinarith only [h,hh,hy]
  exact merge_tangent (sub_pos.mp hsv) hu hA hp'' hq''
end Glass.Interaction12
