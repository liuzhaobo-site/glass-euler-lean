import Next.PositiveOrder

open Real Set
namespace Glass

theorem fan_spread {γ : ℝ} (hg : 1 < γ) {i : Fin 3} (hi : i = 0 ∨ i = 2)
    (p : ℝ × ℝ × ℝ) {σ s B : ℝ} (hs : 0 < σ) (hv : PositiveSpeed γ i σ p s)
    (hb : ∀ r ∈ Icc (0:ℝ) σ, acousticC γ (spaceWave γ i r p).1 (spaceWave γ i r p).2.2 ≤ B) :
    ∀ r ∈ Icc (0:ℝ) σ, |fanSpeed γ i (spaceWave γ i r p) - s| ≤ B*σ := by
  let ε : ℝ := if i = 0 then -1 else 1
  have he : ε^2 = 1 := by unfold ε; split <;> norm_num
  let F := fun r => ε * acousticC γ (simpleQ ε p.1 r) p.2.2
  have eq (r : ℝ) (hr : 0 ≤ r) : fanSpeed γ i (spaceWave γ i r p) = F r := by
    rw [spaceWave_simple hg hi hr,fanSpeed,ite_eq_right (show i ≠ 1 by omega)]
    rfl
  have hd (r : ℝ) (_ : r ∈ Icc (0:ℝ) σ) : DifferentiableAt ℝ F r :=
    (simple_speed_deriv γ he _ _ r).differentiableAt
  have hD (r : ℝ) (hr : r ∈ Icc (0:ℝ) σ) : ‖deriv F r‖ ≤ B := by
    have hu := hb r hr
    rw [spaceWave_simple hg hi hr.1] at hu
    have hq := acousticC_pos hg (simpleQ ε p.1 r) p.2.2
    unfold F
    rw [(simple_speed_deriv γ he _ _ r).deriv,Real.norm_eq_abs,abs_of_pos
      (mul_pos (by linarith [(alpha_bounds hg).2]) hq)]
    exact (mul_le_of_le_one_left hq.le (by linarith [(alpha_bounds hg).1])).trans hu
  have hm := (convex_Icc (0:ℝ) σ).norm_image_sub_le_of_norm_deriv_le hd hD
    (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le)
  rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,abs_of_pos hs,← eq σ hs.le,
    ← eq 0 le_rfl,spaceWave_zero hg] at hm
  intro r hr
  have ho := (fanSpeed_strictMono hg hi p).monotoneOn
  have hn := ho (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.1) hr.1
  have hp := ho (mem_Ici.mpr hr.1) (mem_Ici.mpr hs.le) hr.2
  simp only [spaceWave_zero hg] at hn
  apply abs_le.mpr
  constructor <;> linarith only [hn,hp,(hv hs).1,(hv hs).2,(le_abs_self _).trans hm]

end Glass

