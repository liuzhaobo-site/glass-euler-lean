import Next.ShockLoss
import Next.BehindReduction

open Real Set
noncomputable section
namespace Glass
variable {γ b : ℝ}

/-- Normal trace for integration against dx along t = Γ(x). -/
def gammaFlux (γ b : ℝ) (w : State) := w + (1/chi γ b) • flux γ w

theorem gammaFlux_eq (hg : 1 < γ) (b : ℝ) (w : State) :
    gammaFlux γ b w = (1/chi γ b) • normalFlux γ b w := by
  rw [gammaFlux,normalFlux,smul_add,smul_smul,one_div,inv_mul_cancel₀ (chi_pos hg b).ne',
    one_smul,add_comm]

theorem gammaFlux_dist (hg : 1 < γ) (hb : 0 < b) (w z : State) :
    dist (gammaFlux γ b w) (gammaFlux γ b z) ≤
      dist (normalFlux γ b w) (normalFlux γ b z) := by
  rw [gammaFlux_eq hg,gammaFlux_eq hg,dist_eq_norm_sub,dist_eq_norm_sub,
    ← smul_sub,norm_smul,Real.norm_of_nonneg (div_pos one_pos (chi_pos hg b)).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_chi_le hg hb)

theorem gamma_loss (hg : 1 < γ) (hb : 0 < b) {u w : ℝ × ℝ} {s z e : ℝ}
    (he : shockLoss hg b u w s z ≤ e) :
    let U := incidentState hg b u s
    let V := transmittedState hg b w z
    dist U (incidentState hg b w z) ≤ e ∧
    (∀ i, |gammaFlux γ b U i - gammaFlux γ b V i| ≤ e) ∧
    max (entropy γ U - entropy γ V) 0 ≤ e := by
  intro U V
  unfold shockLoss at he
  dsimp only at he
  simp only [max_le_iff] at he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he
  refine ⟨h₁,fun i => ?_,max_le ?_ h₄⟩
  · have ht := (gammaFlux_dist hg hb U V).trans h₂
    rw [dist_eq_norm_sub] at ht
    exact (PiLp.norm_apply_le (gammaFlux γ b U - gammaFlux γ b V) i).trans ht
  · have hχ := chi_pos hg b
    have h := (div_le_iff₀ hχ).mp (inv_chi_le hg hb)
    change chi γ b * (entropy γ U - entropy γ V) ≤ e at h₃
    exact (mul_le_mul_iff_right₀ hχ).mp
      (h₃.trans (by simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (show 1 ≤ chi γ b by simpa using h) h₄)))

end Glass
