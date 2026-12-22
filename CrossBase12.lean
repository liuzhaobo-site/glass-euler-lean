import TangentCross12
open Real Set Metric
open scoped NNReal
noncomputable section
namespace Glass.Interaction12

/-- Left state of an outgoing family in the ordered three-wave fan. -/
def fanBase (γ : ℝ) (p A : ℝ × ℝ × ℝ) (i : Fin 3) :=
    if i = 0 then p else if i = 1 then spaceWave γ 0 A.1 p
    else spaceWave γ 1 A.2.1 (spaceWave γ 0 A.1 p)

theorem crossing_base_bounds {γ : ℝ} (hg : 1 < γ) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ L : ℝ, 0 < L ∧ ∀ {i j : Fin 3} {x y C : ℝ} {p : ℝ × ℝ × ℝ} {A : WaveEvent.Result} {m : Bool},
      j < i → 0 ≤ C → |x| ≤ 1 → |y| ≤ 1 → ‖A.1‖ ≤ 1 →
      p ∈ K → spaceWave γ 0 A.1.1 p ∈ K →
      WaveEvent.Solves γ C p (.ordinary i j x y m) A →
      ‖fanBase γ p A.1 i-p‖ ≤ L*(1+2*C)*|y| ∧
      ‖fanBase γ p A.1 j-spaceWave γ i x p‖ ≤ L*(2+C)*|x| := by
  obtain ⟨L,hL,mag⟩ := wave_magnitude hg hK
  refine ⟨L,hL,?_⟩
  intro i j x y C p A m hij hC hx hy hA hp hp' hsolve
  have hne : i ≠ j := hij.ne'
  obtain ⟨hi,hj,hk⟩ := interaction_components hne hsolve
  have h₀ : |A.1.1| ≤ 1 := ((Real.norm_eq_abs _).symm.trans_le (norm_fst_le A.1) : |A.1.1| ≤ ‖A.1‖).trans hA
  have h₁ : |A.1.2.1| ≤ 1 := by
    have h := (norm_fst_le A.1.2).trans (norm_snd_le A.1)
    simpa [Real.norm_eq_abs] using h.trans hA
  have hM₀ := mag 0 p hp A.1.1 h₀
  have hM₁ := mag 1 (spaceWave γ 0 A.1.1 p) hp' A.1.2.1 h₁
  have hMx := mag i p hp x hx
  have hBase₂ : ‖spaceWave γ 1 A.1.2.1 (spaceWave γ 0 A.1.1 p)-p‖ ≤ L*|A.1.2.1|+L*|A.1.1| :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hM₁ hM₀)
  have hprodY : C*|x| * |y| ≤ C*|y| := by
    have h := mul_le_mul_of_nonneg_left hx hC
    simpa using mul_le_mul_of_nonneg_right h (abs_nonneg y)
  have hprodX : C*|x| * |y| ≤ C*|x| := mul_le_of_le_one_right (by positivity) hy
  have hprodY' : L*(C*|x| * |y|) ≤ L*(C*|y|) := mul_le_mul_of_nonneg_left hprodY hL.le
  have hprodX' : L*(C*|x| * |y|) ≤ L*(C*|x|) := mul_le_mul_of_nonneg_left hprodX hL.le
  have absY (z : ℝ) (h : |z-y| ≤ C*|x| * |y|) : L*|z| ≤ L*(|y|+C*|y|) := by
    have hh := abs_sub_le z y 0
    simp only [sub_zero] at hh
    exact mul_le_mul_of_nonneg_left (hh.trans (by linarith [h,hprodY])) hL.le
  have absNewY (z : ℝ) (h : |z| ≤ C*|x| * |y|) := (mul_le_mul_of_nonneg_left h hL.le).trans hprodY'
  have absNewX (z : ℝ) (h : |z| ≤ C*|x| * |y|) := (mul_le_mul_of_nonneg_left h hL.le).trans hprodX'
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals simp [waveComponent] at hi hj
  · simp [fanBase]
    refine ⟨hM₀.trans ?_,?_⟩
    · nlinarith [absY _ hj,mul_nonneg (mul_nonneg hL.le hC) (abs_nonneg y)]
    · rw [norm_sub_rev]
      exact hMx.trans (by nlinarith [mul_nonneg (mul_nonneg hL.le (show 0 ≤ 1+C by positivity)) (abs_nonneg x)])
  · have hn := hk 1 (by decide) (by decide)
    simp [waveComponent] at hn
    simp [fanBase]
    refine ⟨hBase₂.trans ?_,?_⟩
    · nlinarith [absY _ hj,absNewY _ hn]
    · rw [norm_sub_rev]
      exact hMx.trans (by nlinarith [mul_nonneg (mul_nonneg hL.le (show 0 ≤ 1+C by positivity)) (abs_nonneg x)])
  · have hn := hk 0 (by decide) (by decide)
    simp [waveComponent] at hn
    simp [fanBase]
    refine ⟨hBase₂.trans ?_,?_⟩
    · nlinarith [absY _ hj,absNewY _ hn]
    · have hMx' : ‖p-spaceWave γ 2 x p‖ ≤ L*|x| := by rw [norm_sub_rev]; exact hMx
      have hT := (norm_sub_le_norm_sub_add_norm_sub (spaceWave γ 0 A.1.1 p) p (spaceWave γ 2 x p)).trans
          (add_le_add hM₀ hMx')
      refine hT.trans ?_
      nlinarith [absNewX _ hn,mul_nonneg hL.le (abs_nonneg x)]
end Glass.Interaction12
