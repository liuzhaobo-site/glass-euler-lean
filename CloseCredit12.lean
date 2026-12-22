import Weight12

/-! Simultaneous absorption of weighted compensators and contact
rates. The smallness bound is independent of both discretizations. -/
noncomputable section
open Set Real
namespace Glass.Reverse12.Weighted.RateMap

theorem close_credit {C K T E : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hT : 0 < T) (hE : 0 < E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {V M U D Q d : ℝ},
      0 < V → V ≤ ε → 0 ≤ M → 0 ≤ Q → d ≤ M → U ≤ 2*E*M → D ≤ K*V*Q →
      Q ≤ C*(V*(U+D+d))*(8*V^2) + C*V^2*(4*V*U) + 288*T*V*Q →
      Q ≤ 2*(24*E+8)*C*V^3*M ∧ U+D ≤ (2*E+1)*M := by
  refine ⟨min (min 1 (1/(1152*T))) (min (1/(32*C*K)) (1/(2*(24*E+8)*C*K))),
    by positivity,?_⟩
  intro V M U D Q d hV hε hM hQ hd hU hD h
  simp only [le_min_iff] at hε
  have hv : V^4 ≤ V := by
    simpa only [pow_one] using pow_le_pow_of_le_one hV.le hε.1.1 (by decide : 1 ≤ (4:ℕ))
  have h₁ : 288*T*V ≤ 1/4 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 1152*T)).mp hε.1.2]
  have h₂ : 8*C*K*V^4 ≤ 1/4 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 32*C*K)).mp (hv.trans hε.2.1)]
  have h₃ : 2*(24*E+8)*C*K*V^4 ≤ 1 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*(24*E+8)*C*K)).mp (hv.trans hε.2.2)]
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hU hD) hd)
    (by positivity : 0 ≤ 8*C*V^3)
  have h₅ := mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 4*C*V^3)
  have h₆ : Q ≤ 2*(24*E+8)*C*V^3*M := by
    linarith only [h,h₄,h₅,mul_le_mul_of_nonneg_right h₁ hQ,mul_le_mul_of_nonneg_right h₂ hQ]
  have h₇ := hD.trans (mul_le_mul_of_nonneg_left h₆ (by positivity))
  exact ⟨h₆,by linarith only [hU,h₇,mul_le_mul_of_nonneg_right h₃ hM]⟩

end Glass.Reverse12.Weighted.RateMap
