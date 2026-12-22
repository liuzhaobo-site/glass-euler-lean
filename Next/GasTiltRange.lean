import Next.GasTiltMap
import Next.TraceUniform

/-! §6.2. At fixed entropy, a sixth-order acoustic displacement from
the transmitted trace stays of sixth order in tilted coordinates. -/
open Metric
namespace Glass

theorem stateTilt_range {γ : ℝ} (hg : 1 < γ) {M L : ℝ} (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ w : ShockParam, ‖w‖ ≤ M → 0 < w.1 → w.1 ≤ 1 →
      ∀ z : ℝ × ℝ, dist z (outgoingPair hg w) ≤ L*w.1^6 →
        dist (stateTilt γ w.1 (z,w.2.2)) (tiltMap hg w) ≤ K*w.1^6 := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ShockParam) M).exists_bound_of_continuousOn
    (outgoing_smooth hg).continuous.continuousOn
  obtain ⟨A,hA,hlip⟩ := stateTilt_lip hg (max (L+B) M)
  refine ⟨A*L,mul_pos hA hL,?_⟩
  intro w hw hb hb' z hz
  have hq := hB w (mem_closedBall_zero_iff.mpr hw)
  have hs := (norm_snd_le w.2).trans ((norm_snd_le w).trans hw)
  have hbound : ‖z‖ ≤ L+B := by
    have h := dist_triangle z (outgoingPair hg w) 0
    rw [dist_zero_right,dist_zero_right] at h
    exact h.trans (add_le_add
      (hz.trans (mul_le_of_le_one_right hL.le (pow_le_one₀ hb.le hb'))) hq)
  have hz' : ‖(z,w.2.2)‖ ≤ max (L+B) M := by
    rw [Prod.norm_def]
    exact max_le_max hbound hs
  have hq' : ‖(outgoingPair hg w,w.2.2)‖ ≤ max (L+B) M := by
    rw [Prod.norm_def]
    exact max_le_max (hq.trans (le_add_of_nonneg_left hL.le)) hs
  have h := hlip w.1 ⟨hb.le,hb'⟩ _ _ hz' hq'
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hz hA.le)

end Glass
