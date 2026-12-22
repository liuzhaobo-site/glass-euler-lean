import MergeActual12
open Real Finset
noncomputable section
namespace Glass.Interaction12

theorem cubic_transverse_shift {ι : Type*} [Fintype ι]
    {a b s v ξ ζ k S C : ℝ} {m w : ι → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 1) (hk : 0 < k) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hgap : k*(a+b)/2 ≤ s-v) (hs : |s| ≤ S) (hw : ∀ i, |w i| ≤ S)
    (hm : ∀ i, 0 ≤ m i) (hM : ∑ i,m i ≤ C*a*b*(a+b)) :
    ∑ i,m i*|crossingShift s v (w i) ξ ζ| ≤ C*(1+4*S/k)*a*b*(|ξ|+|ζ|) := by
  have hmass : 0 < a+b := by positivity
  have hpos : 0 < s-v := lt_of_lt_of_le (by positivity) hgap
  have hshift (i : ι) : |crossingShift s v (w i) ξ ζ| ≤
      (1+4*S/(k*(a+b)))*(|ξ|+|ζ|) := by
    unfold crossingShift
    have h₁ : |w i-s| ≤ 2*S := by linarith only [(abs_sub _ _).trans (add_le_add (hw i) hs)]
    have hd : |(w i-s)/(s-v)| ≤ 4*S/(k*(a+b)) := by
      rw [abs_div,abs_of_pos hpos]
      refine (div_le_div_of_nonneg_right h₁ hpos.le).trans ?_
      apply (div_le_div_iff₀ hpos (by positivity : 0 < k*(a+b))).mpr
      nlinarith [mul_le_mul_of_nonneg_left hgap (show 0 ≤ 4*S by positivity)]
    have he := (abs_sub ζ ξ).trans_eq (add_comm _ _)
    rw [abs_div,abs_of_pos hpos] at hd
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_mul,abs_sub_comm s (w i),abs_of_pos hpos]
    have hh : |w i-s| * |ζ-ξ|/(s-v) ≤ (4*S/(k*(a+b)))*(|ξ|+|ζ|) := by
      calc
        _ = (|w i-s|/(s-v)) * |ζ-ξ| := by ring
        _ ≤ _ := mul_le_mul hd he (abs_nonneg _) (by positivity)
    nlinarith only [hh,abs_nonneg ξ,abs_nonneg ζ]
  calc
    _ ≤ ∑ i,m i*((1+4*S/(k*(a+b)))*(|ξ|+|ζ|)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hshift i) (hm i)
    _ = (∑ i,m i)*((1+4*S/(k*(a+b)))*(|ξ|+|ζ|)) := (sum_mul _ _ _).symm
    _ ≤ C*a*b*(a+b)*((1+4*S/(k*(a+b)))*(|ξ|+|ζ|)) := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = C*a*b*((a+b)+4*S/k)*(|ξ|+|ζ|) := by field_simp [hk.ne',hmass.ne'] <;> ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (add_le_add_right hab (4*S/k)) (show 0 ≤ C*a*b by positivity)
      simpa [mul_assoc,mul_comm,mul_left_comm,add_comm] using mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ |ξ|+|ζ|)
end Glass.Interaction12
