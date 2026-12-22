import Next.TraceCode

open Real Metric Set
open scoped NNReal
noncomputable section
namespace Glass
variable {γ b : ℝ}

/-- Pointwise loss charged on Γ after changing the observed incoming u
and outgoing entropy. The last component retains only entropy loss. -/
def shockLoss (hg : 1 < γ) (b : ℝ) (u w : ℝ × ℝ) (s z : ℝ) :=
  let f := incidentState hg b u s
  let g := incidentState hg b w z
  let v := transmittedState hg b w z
  max (dist f g) (max (dist (normalFlux γ b f) (normalFlux γ b v))
    (max (chi γ b * (entropy γ f - entropy γ v)) 0))

theorem shockLoss_nonneg (hg : 1 < γ) (b : ℝ) (u w : ℝ × ℝ) (s z : ℝ) :
    0 ≤ shockLoss hg b u w s z := le_max_of_le_left dist_nonneg

theorem shockLoss_le (hg : 1 < γ) {u w : ℝ × ℝ} {s z : ℝ}
    (hd : 0 < fixedStrength hg b w.1 z) :
    shockLoss hg b u w s z ≤
      dist (traceCode hg (b,u,s)) (traceCode hg (b,w,z)) := by
  unfold shockLoss
  dsimp only
  rw [normal_fixed]
  simp only [traceCode,incidentMap,Prod.dist_eq]
  have hh := fixed_production hg b w z hd
  refine max_le (le_max_left _ _) (le_max_of_le_right (max_le (le_max_left _ _)
    (le_max_of_le_right (max_le ?_ dist_nonneg))))
  rw [Real.dist_eq]
  apply le_trans _ (le_abs_self _)
  linarith only [hh]

theorem shockLoss_bound (hg : 1 < γ) (M : ℝ) :
    ∃ K : ℝ≥0, ∀ {b : ℝ} {u w : ℝ × ℝ} {s z : ℝ},
      ‖((b,u,s) : ShockParam)‖ ≤ M → ‖((b,w,z) : ShockParam)‖ ≤ M →
      0 < fixedStrength hg b w.1 z →
      shockLoss hg b u w s z ≤ (K:ℝ) * (‖w-u‖ + ‖z-s‖) := by
  obtain ⟨K,hK⟩ := code_lip hg M
  refine ⟨K,?_⟩
  intro b u w s z hu hw hd
  refine (shockLoss_le hg hd).trans
    ((hK.dist_le_mul _ (mem_closedBall_zero_iff.mpr hu) _
      (mem_closedBall_zero_iff.mpr hw)).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg))
  rw [dist_comm]
  rw [Prod.dist_eq, dist_self, Prod.dist_eq, dist_eq_norm_sub, dist_eq_norm_sub]
  exact max_le (by positivity) (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _)))

end Glass
