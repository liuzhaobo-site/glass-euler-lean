import Paper.Sections.Inverse
import Paper.Sections.PrincipalDrift

open Metric Real
open scoped ContDiff
namespace Glass

/-- §5.1. Uniform speed estimate for the right-going wave train,
including the zero-strength speed at a rarefaction endpoint. -/
theorem train_speed {γ : ℝ} (hg : 1 < γ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ q S σ b v : ℝ, 0 < b → b ≤ ε →
      |q| ≤ b → |S - entropy γ (reference γ)| ≤ b → |σ| ≤ b →
      |v - acousticC γ q S * chi γ σ| ≤ b^2 → |v-1| ≤ C*b := by
  let p : ℝ × ℝ × ℝ := (0,entropy γ (reference γ),0)
  let F := fun z : ℝ × ℝ × ℝ => acousticC γ z.1 z.2.1 * chi γ z.2.2
  have hc : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => acousticC γ z.1 z.2.1) := by
    simp only [acousticC,cOut,div_eq_mul_inv]
    fun_prop
  have hχ : ContDiff ℝ ∞ (chi γ) := by
    rw [← show (fun s => exp (log (chi γ s))) = chi γ from funext fun s => exp_log (chi_pos hg s)]
    exact (logChi_smooth hg).exp
  have hF : ContDiff ℝ ∞ F := hc.mul (hχ.comp (contDiff_snd.comp contDiff_snd))
  have hp : pressure γ (reference γ) = 1 :=
    pressure_conserved hg (w := triple γ 0 1) (one_pos.trans hg)
  have hr := acousticC_reference hg
  rw [hp,log_one] at hr
  have h₀ : F p = 1 := by simp [F,p,hr]
  obtain ⟨K,hK⟩ := hF.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall p 1) (isCompact_closedBall _ _)
  refine ⟨1,1+(K:ℝ),one_pos,by positivity,?_⟩
  intro q S σ b v hb hb' hq hS hσ hv
  have hd : dist (q,S,σ) p ≤ b := by
    simp only [p,Prod.dist_eq,Real.dist_eq,sub_zero]
    exact max_le hq (max_le hS hσ)
  have h := hK.dist_le_mul (q,S,σ) (mem_closedBall.mpr (hd.trans hb')) p
    (mem_closedBall_self zero_le_one)
  rw [h₀,Real.dist_eq] at h
  refine (abs_sub_le v (F (q,S,σ)) 1).trans ?_
  rw [add_mul,one_mul]
  exact add_le_add (hv.trans (by nlinarith only [hb,hb']))
    (h.trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg))

end Glass
