import WeightSign12
/-! A stable oriented speed inequality under the sharp mixed
connector error. Its small coefficient at |v| can be absorbed in
the positive secant slope, without adding a pure same-family term. -/
noncomputable section
open Real Set
namespace Glass.MixedGrid12

theorem sign_orient (d : Bool) (v : ℝ) : |orient d * sgn v| = 1 := by
  rw [abs_mul,sgn_unit]
  cases d <;> simp [orient]

theorem slope_with_error {d : Bool} {z v B A E g : ℝ}
    (hB : 2*g ≤ B) (hA : B+g ≤ A) (hg : 0 ≤ g)
    (hz : |z-B*(orient d*v)| ≤ A*E+g* |v|) :
    g* |v| -A*E ≤ orient d*sgn v*z ∧ |z| ≤ A*(|v| +E) := by
  have ho : |orient d| = 1 := by cases d <;> simp [orient]
  have h₁ : orient d * orient d = 1 := by cases d <;> simp [orient]
  have h₂ := mul_le_mul_of_nonneg_right hB (abs_nonneg v)
  have h₃ := mul_le_mul_of_nonneg_right hA (abs_nonneg v)
  constructor
  · have hf : |orient d*sgn v*z - B*(|v|)| ≤ A*E + g* |v| := by
      rw [show orient d*sgn v*z - B* |v| = orient d*sgn v*(z-B*(orient d*v)) by
        rw [← sgn_mul v]
        linear_combination B*sgn v*v*h₁,abs_mul,sign_orient,one_mul]
      exact hz
    linarith only [h₂,(abs_le.mp hf).1]
  have h₄ := abs_sub_abs_le_abs_sub z (B*(orient d*v))
  rw [abs_mul,abs_mul,ho,one_mul,abs_of_nonneg (by linarith : 0 ≤ B)] at h₄
  linarith only [h₃,h₄,hz]

theorem orient_estimate {d : Bool} {c s c' s' u v α B C E g : ℝ}
    (hC : 1 ≤ C) (hg : 0 ≤ g) (hg' : g ≤ 1) (hE : 0 ≤ E)
    (hB : 2*g ≤ B) (hB' : B ≤ C) (hα : |α| ≤ 1)
    (hs : C^2* |α| ≤ g) (hu : |u| ≤ 1)
    (hc : |c-c'| ≤ C*E) (hv : |s-s'| ≤ C*E)
    (he : c'-s' = B*(orient d*u-α))
    (hm : |v-(u-orient d*α)| ≤ C* |α| *(E+ |u| * |v|)) :
    g* |v| -3*C^2*E ≤ orient d*sgn v*(c-s) ∧ |c-s| ≤ 3*C^2*(|v| +E) := by
  have hC' := zero_le_one.trans hC
  have hCC : C ≤ C^2 := by nlinarith
  have hB₀ : 0 ≤ B := by linarith
  apply slope_with_error hB (by linarith) hg
  have hid : c-s-B*(orient d*v) =
      (c-c')-(s-s') - B*orient d*(v-(u-orient d*α)) := by
    cases d <;> simp only [orient,ite_true,ite_false,Bool.false_eq_true] at he ⊢
      <;> linear_combination he
  rw [hid]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hc hv)) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg hB₀,show |orient d| = 1 by cases d <;> simp [orient],mul_one]
  have h₁ := mul_le_mul hB' hm (abs_nonneg _) hC'
  have h₂ := mul_le_mul_of_nonneg_right hα (mul_nonneg (sq_nonneg C) hE)
  have h₃ := mul_le_mul_of_nonneg_right hs (abs_nonneg v)
  have h₄ := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ C^2* |α| * |v| by positivity)
  have h₅ := mul_le_mul_of_nonneg_right hCC hE
  linarith only [h₁,h₂,h₃,h₄,h₅]

end Glass.MixedGrid12

