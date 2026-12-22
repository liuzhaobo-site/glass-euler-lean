import CrossBase12
import SpeedConsistency12
open Set Real
noncomputable section
namespace Glass.Interaction12

/-- At an actual distinct-family event, speed changes are controlled by
the opposing wave strength and front discretization error. -/
theorem crossing_speed_bounds {γ C : ℝ} (hg : 1 < γ) (hC : 0 ≤ C) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ L : ℝ, 0 < L ∧ ∀ {i j : Fin 3} {x y δ s v u w : ℝ} {p : ℝ × ℝ × ℝ}
      {A : WaveEvent.Result} {m : Bool},
      j < i → 0 ≤ δ → |x| ≤ 1 → |y| ≤ 1 → ‖A.1‖ ≤ 1 → p ∈ K → spaceWave γ 0 A.1.1 p ∈ K →
      WaveEvent.Solves γ C p (.ordinary i j x y m) A →
      FrontAccuracy γ δ K p i x s →
      FrontAccuracy γ δ K (spaceWave γ i x p) j y v →
      FrontAccuracy γ δ K (fanBase γ p A.1 i) i (waveComponent i A.1) u →
      FrontAccuracy γ δ K (fanBase γ p A.1 j) j (waveComponent j A.1) w →
      |u-s| ≤ L*(δ+|y|) ∧ |w-v| ≤ L*(δ+|x|) := by
  obtain ⟨P,hP,base⟩ := crossing_base_bounds hg hK
  obtain ⟨D,hD,speed⟩ := front_speed_stability hg hK
  let Q := 2+C+P*(3+3*C)
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨D*Q,by positivity,?_⟩
  intro i j x y δ s v u w p A m hij hd hx hy hA hp hp' hsolve hs hv hu hw
  obtain ⟨hb₁,hb₂⟩ := base hij hC hx hy hA hp hp' hsolve
  obtain ⟨ha₁,ha₂,_⟩ := interaction_components hij.ne' hsolve
  have h₁ := speed hd hd hu hs
  have h₂ := speed hd hd hw hv
  have hxy₁ : C*|x| * |y| ≤ C*|y| := by simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hC) (abs_nonneg y)
  have hxy₂ : C*|x| * |y| ≤ C*|x| := mul_le_of_le_one_right (by positivity) hy
  constructor
  · refine h₁.trans ?_
    have h := mul_le_mul_of_nonneg_left (ha₁.trans hxy₁) hD.le
    have hh := mul_le_mul_of_nonneg_left hb₁ hD.le
    unfold Q
    nlinarith only [h,hh,mul_nonneg (mul_nonneg hD.le (show 0 ≤ C+P*(3+3*C) by positivity)) hd,
      mul_nonneg (mul_nonneg hD.le (show 0 ≤ 2+P*(2+C) by positivity)) (abs_nonneg y)]
  · refine h₂.trans ?_
    have h := mul_le_mul_of_nonneg_left (ha₂.trans hxy₂) hD.le
    have hh := mul_le_mul_of_nonneg_left hb₂ hD.le
    unfold Q
    nlinarith only [h,hh,mul_nonneg (mul_nonneg hD.le (show 0 ≤ C+P*(3+3*C) by positivity)) hd,
      mul_nonneg (mul_nonneg hD.le (show 0 ≤ 2+P*(1+2*C) by positivity)) (abs_nonneg x)]
end Glass.Interaction12
