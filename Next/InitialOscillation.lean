import Next.PostMap
import Next.PostGap
import Next.ParamNear

open Real Set Metric
open scoped NNReal
namespace Glass.ForwardGrid

variable {γ : ℝ}

theorem initial_oscillation (hg : 1 < γ) {C R ρ : ℝ}
    (hC : 0 ≤ C) (hr : 0 ≤ R) (hρ : 0 < ρ) :
    ∃ η L : ℝ, 0 < η ∧ 0 < L ∧ ∀ {n j : ℕ} {c b D : ℝ}
    {G : ForwardGrid n c b} {a : G.Input}, G.Ready R a → G.Estimates γ C D j →
    0 < n → 0 < c → c ≤ 1 → 0 < b → b ≤ 1 → b ≤ η →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ b →
    2*(R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ b →
    ∀ x y : ℝ,
      postMap hg (a.param x) ∈ closedBall (reference γ) ρ ∧
      dist (postMap hg (a.param x)) (postMap hg (a.param y)) ≤ L*b^6 ∧
      dist (tiltMap hg (a.param x)) (tiltMap hg (a.param y)) ≤ L*b^6 := by
  obtain ⟨ε,hε,hclose⟩ := Metric.continuousAt_iff.mp
    ((post_smooth hg).continuous.continuousAt (x := refParam γ)) ρ hρ
  obtain ⟨η,hη,hnear⟩ := param_near hg hε
  obtain ⟨K,hK⟩ := ((post_smooth hg).prodMk (tilt_smooth hg)).contDiffOn.exists_lipschitzOnWith
    (by decide) (convex_closedBall (refParam γ) ε) (isCompact_closedBall _ _)
  refine ⟨η,K*(C+R)+1,hη,by positivity,?_⟩
  intro n j c b D G a h he hn hc hc' hb hb' hη' hu hs x y
  have hm := hnear h he hn hr hb hη' hu hs
  have hx := hclose (hm x)
  have heq : postMap hg (refParam γ) = reference γ := post_reference hg
  rw [heq] at hx
  refine ⟨mem_closedBall.mpr hx.le,?_⟩
  have hdist := hK.dist_le_mul _ (mem_closedBall.mpr (hm x).le) _ (mem_closedBall.mpr (hm y).le)
  rw [Prod.dist_eq] at hdist
  apply max_le_iff.mp
  refine hdist.trans ((mul_le_mul_of_nonneg_left
    (h.oscillation he hr hc hc' hb hb' hC x y) K.coe_nonneg).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end Glass.ForwardGrid
