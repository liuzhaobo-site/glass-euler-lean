import WeightSign12
import WeightPiece12

/-! Same-family crossings. The signed residual is handled by conservation,
the scalar coefficient by genuine nonlinearity. No assumption on the
signs of neighbouring connecting strengths is necessary. -/
noncomputable section
open Real Set
namespace Glass.MixedGrid12
namespace ReservePair

variable {u v s c₀ c₁ H α κ A E g δ : ℝ} {d : Bool} {P Q : ℝ → ℝ}

theorem compression_cost {B z σ : ℝ}
    (hσ : 0 ≤ σ) (hB : B ∈ Icc (1:ℝ) 4) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hg : 0 ≤ g) (hk : κ*σ ≤ 1) (hu : |u| ≤ 2*σ)
    (hz : g* |v| -A*E ≤ z) :
    -B* |u| *z ≤ 28*A*σ*E-κ*σ*g* |u| * |v| := by
  have h₁ := mul_le_mul_of_nonneg_left hz (mul_nonneg (zero_le_one.trans hB.1) (abs_nonneg u))
  have h₂ := mul_le_mul_of_nonneg_right (hk.trans hB.1)
    (mul_nonneg (mul_nonneg hg (abs_nonneg u)) (abs_nonneg v))
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul hB.2 hu (abs_nonneg u)
    (by norm_num)) (mul_nonneg hA hE)
  linarith only [h₁,h₂,h₃,mul_nonneg (mul_nonneg hA hσ) hE]

theorem expansion_cost {B z σ : ℝ}
    (hσ : 0 ≤ σ) (hB : B ∈ Icc (1:ℝ) 4) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hg : 0 ≤ g) (hgA : g ≤ A) (hk : κ*σ ≤ 1) (hu : |u| ≤ 2*σ)
    (hv : |v| ≤ 2*E) (hz : |z| ≤ A*(|v| +E)) :
    -B* |u| *z ≤ 28*A*σ*E-κ*σ*g* |u| * |v| := by
  have h₁ := mul_le_mul (mul_le_mul hB.2 hu (abs_nonneg u) (by norm_num))
    (hz.trans (mul_le_mul_of_nonneg_left
      (show |v| +E ≤ 3*E by linarith) hA)) (by positivity)
      (by positivity)
  have h₀ := mul_le_mul_of_nonneg_left (neg_le_abs z) (mul_nonneg (zero_le_one.trans hB.1) (abs_nonneg u))
  have h₂ := mul_le_mul_of_nonneg_right hk
    (mul_nonneg (mul_nonneg hg (abs_nonneg u)) (abs_nonneg v))
  have h₃ := mul_le_mul (mul_le_mul hgA hu (abs_nonneg _) hA) hv (abs_nonneg v)
    (by positivity)
  linarith only [h₀,h₁,h₂,h₃]

theorem keep_cost {z σ : ℝ} (hσ : 0 ≤ σ) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hk : 0 ≤ κ) (hu : κ* |u| ≤ 1) (hz : g* |v| -A*E ≤ orient d*sgn v*z) :
    κ*σ*(-orient d*sgn v)* |u| *z ≤ 28*A*σ*E-κ*σ*g* |u| * |v| := by
  have h₁ := mul_le_mul_of_nonneg_left hz (mul_nonneg (mul_nonneg hk hσ) (abs_nonneg u))
  have h₂ := mul_le_mul_of_nonneg_right hu (mul_nonneg (mul_nonneg hA hσ) hE)
  linarith only [h₁,h₂,mul_nonneg (mul_nonneg hA hσ) hE]

theorem same_coeff
    (h : ReservePair H |α| (fun v => -orient d*sgn v) P Q)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hδ : δ ≤ E) (hg : 0 ≤ g) (hgA : g ≤ A)
    (hk : 0 ≤ κ) (hH : κ*H ≤ 1) (hu : κ* |u| ≤ 1) (hσ : κ* |α| ≤ 1)
    (hα : 0 < α → |α| ≤ δ) (he : |v-(u-orient d*α)| ≤ |α| / 2)
    (hz : g* |v| -A*E ≤ orient d*sgn v*(c₀-s)) (hz' : |c₀-s| ≤ A*(|v| +E)) :
    ((1+κ*Q v)*(sgn v*sgn u)-(1+κ*P u))* |u| *(c₀-s) ≤
      28*A* |α| *E-κ* |α| *g* |u| * |v| := by
  by_cases hs : 0 < u ↔ 0 < v
  · have hh : sgn v*sgn u = 1 := by
      by_cases h' : 0 < u
      · simp [sgn,h',hs.mp h']
      simp [sgn,h',mt hs.mpr h']
    have hc : (1+κ*Q v)*(sgn v*sgn u)-(1+κ*P u) = κ* |α| *(-orient d*sgn v) := by
      rw [hh,h.sign u v hs,mul_assoc κ |α|,← h.change v]
      ring
    rw [hc]
    exact keep_cost (abs_nonneg _) hA hE hk hu hz
  rw [(sgn_distinct hs).1,show (1+κ*Q v)*(-1)-(1+κ*P u) =
    -(2+κ*Q v+κ*P u) by ring]
  have hB : 2+κ*Q v+κ*P u ∈ Icc (1:ℝ) 4 := by
    obtain ⟨hp,hp'⟩ := h.left u
    obtain ⟨hq,hq'⟩ := h.right v
    constructor
    · linarith [mul_nonneg hk hp,mul_nonneg hk hq]
    linarith [mul_le_mul_of_nonneg_left hp' hk,mul_le_mul_of_nonneg_left hq' hk]
  obtain ⟨h₁,h₂|h₂⟩ := cross_sign hs hα he
  · apply compression_cost (abs_nonneg _) hB hA hE hg hσ h₁
    rw [neg_mul,neg_inj] at h₂
    rwa [h₂,one_mul] at hz
  exact expansion_cost (abs_nonneg _) hB hA hE hg hgA hσ h₁
    (h₂.2.trans (by linarith)) hz'

theorem same_rate
    (h : ReservePair H |α| (fun v => -orient d*sgn v) P Q)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hδ : δ ≤ E) (hg : 0 ≤ g) (hgA : g ≤ A)
    (hk : 0 ≤ κ) (hH : κ*H ≤ 1) (hu : κ* |u| ≤ 1) (hσ : κ* |α| ≤ 1)
    (hα : 0 < α → |α| ≤ δ) (he : |v-(u-orient d*α)| ≤ |α| / 2)
    (hz : g* |v| -A*E ≤ orient d*sgn v*(c₀-s)) (hz' : |c₀-s| ≤ A*(|v| +E))
    (hr : |(c₁-s)*v-(c₀-s)*u| ≤ A* |α| *(E+ |u| * |v|)) :
    priced κ Q s c₁ v - priced κ P s c₀ u ≤
      30*A* |α| *(E+ |u| * |v|)-κ* |α| *g* |u| * |v| := by
  have hw : 1+κ*Q v ∈ Icc (0:ℝ) 2 := by
    constructor
    · exact add_nonneg zero_le_one (mul_nonneg hk (h.right v).1)
    linarith [mul_le_mul_of_nonneg_left (h.right v).2 hk]
  have hb : sgn v*((c₁-s)*v-(c₀-s)*u) ≤ A* |α| *(E+ |u| * |v|) := by
    apply (le_abs_self _).trans
    rwa [abs_mul,sgn_unit,one_mul]
  have hz₀ := mul_le_mul_of_nonneg_left hb hw.1
  have hz₁ := mul_le_mul_of_nonneg_right hw.2
    (show 0 ≤ A* |α| *(E+ |u| * |v|) by positivity)
  have hcoef := same_coeff h hA hE hδ hg hgA hk hH hu hσ hα he hz hz'
  have hq : priced κ Q s c₁ v - priced κ P s c₀ u =
      (1+κ*Q v)*(sgn v*((c₁-s)*v-(c₀-s)*u)) +
      ((1+κ*Q v)*(sgn v*sgn u)-(1+κ*P u))* |u| *(c₀-s) := by
    unfold priced defectFlux
    rw [show (1+κ*Q v)*(sgn v*((c₁-s)*v-(c₀-s)*u)) =
      (1+κ*Q v)*((sgn v*v)*(c₁-s)-sgn v*u*(c₀-s)) by ring,sgn_mul]
    generalize 1+κ*Q v = w
    linear_combination -w*sgn v*(c₀-s) * sgn_abs u
  rw [hq]
  linarith only [hz₀,hz₁,hcoef,show 0 ≤ A* |α| * |u| * |v| by positivity]

end ReservePair
end Glass.MixedGrid12

