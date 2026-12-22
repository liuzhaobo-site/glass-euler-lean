import TangentMerge12
open Real
noncomputable section
namespace Glass.Interaction12

/-- Relative first-order estimates for the two speed intervals give an
absolute product error in the outgoing displacement weights, including
when one of the incoming strengths is much smaller than the other. -/
theorem merge_fraction_error {a b X Y k C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C) (hk : 0 < k)
    (hX : |X-k*a| ≤ C*a*(a+b)) (hY : |Y-k*b| ≤ C*b*(a+b))
    (hgap : k*(a+b)/2 ≤ X+Y) :
    |(a+b)*(X/(X+Y))-a| ≤ (4*C/k)*a*b ∧
      |(a+b)*(Y/(X+Y))-b| ≤ (4*C/k)*a*b := by
  have hm : 0 < a+b := by positivity
  have hg : 0 < X+Y := lt_of_lt_of_le (by positivity) hgap
  have hn : |b*X-a*Y| ≤ 2*C*a*b*(a+b) := by
    have he : b*X-a*Y = b*(X-k*a)-a*(Y-k*b) := by ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb]
    nlinarith only [mul_le_mul_of_nonneg_left hX hb.le,mul_le_mul_of_nonneg_left hY ha.le]
  have he₁ : (a+b)*(X/(X+Y))-a = (b*X-a*Y)/(X+Y) := by
    field_simp [hg.ne']; ring
  have he₂ : (a+b)*(Y/(X+Y))-b = -(b*X-a*Y)/(X+Y) := by
    field_simp [hg.ne']; ring
  have hz : |b*X-a*Y| / (X+Y) ≤ (4*C/k)*a*b := by
    apply (div_le_iff₀ hg).mpr
    refine hn.trans ?_
    have ht := mul_le_mul_of_nonneg_left hgap (show 0 ≤ (4*C/k)*a*b by positivity)
    calc
      2*C*a*b*(a+b) = ((4*C/k)*a*b)*(k*(a+b)/2) := by field_simp [hk.ne']; ring
      _ ≤ _ := ht
  rw [he₁,he₂,abs_div,abs_div,abs_neg,abs_of_pos hg]
  exact ⟨hz,hz⟩

/-- Local displacement estimate with an interaction product correction. -/
theorem merge_shift_product {a b s v u ξ ζ k C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C) (hk : 0 < k)
    (hX : |(u-v)-k*a| ≤ C*a*(a+b)) (hY : |(s-u)-k*b| ≤ C*b*(a+b))
    (hgap : k*(a+b)/2 ≤ s-v) (hu : v ≤ u ∧ u ≤ s) :
    (a+b)*|crossingShift s v u ξ ζ| ≤ a*|ξ|+b*|ζ|+(4*C/k)*a*b*(|ξ|+|ζ|) := by
  have h' : (u-v)+(s-u) = s-v := by ring
  have hm := merge_fraction_error ha hb hC hk hX hY (by rwa [h'])
  rw [h'] at hm
  have hs : v < s := sub_pos.mp (lt_of_lt_of_le (by positivity) hgap)
  exact merge_tangent hs hu (by positivity) (by linarith only [(abs_le.mp hm.1).2])
    (by linarith only [(abs_le.mp hm.2).2])
end Glass.Interaction12
