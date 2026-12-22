import Next.TraceThreshold

namespace Glass

theorem tilt_scale {a κ L : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hL : 0 < L) :
    ∃ η : ℝ, 0 < η ∧ ∀ b : ℝ, 0 < b → b ≤ 1 → b ≤ η →
      L*b^6 < 2*(a*b) ∧ L*b^6 ≤ κ*b^2 := by
  refine ⟨min (a/L) (κ/L),by positivity,?_⟩
  intro b hb hb' h
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
  have he : b^4 ≤ b := pow_le_of_le_one hb.le hb' (by decide)
  have hh (s : ℝ) (hs : b ≤ s/L) : L*b^6 ≤ s*b^2 := by
    rw [show b^6 = b^4*b^2 by ring,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left he hL.le).trans
      ((le_div_iff₀' hL).mp hs)) (sq_nonneg _)
  refine ⟨(hh a h₁).trans_lt ?_,hh κ h₂⟩
  have ht : b^2 ≤ b := pow_le_of_le_one hb.le hb' (by decide)
  linarith only [mul_le_mul_of_nonneg_left ht ha.le,mul_pos ha hb]

end Glass
