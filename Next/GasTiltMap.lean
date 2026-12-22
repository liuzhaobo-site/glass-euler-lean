import Next.PostMap
import Paper.Sections.RelativeFlux

/-! §6.2. Uniform control of the tilted conserved variable from
arbitrary logarithmic pressure, velocity and entropy coordinates. -/
noncomputable section
open Real Metric Set
open scoped ContDiff
namespace Glass

variable {γ : ℝ}

def stateTilt (γ b : ℝ) (w : (ℝ × ℝ) × ℝ) :=
  gammaFlux γ b (gasState γ w.1.1 w.1.2 w.2)

private theorem stateTilt_smooth (hg : 1 < γ) :
    ContDiff ℝ ∞ (fun w : ShockParam => stateTilt γ w.1 w.2) := by
  have hq : ContDiff ℝ ∞ (fun w : ShockParam => w.2.1.1) := by fun_prop
  have hv : ContDiff ℝ ∞ (fun w : ShockParam => w.2.1.2) := by fun_prop
  have hs : ContDiff ℝ ∞ (fun w : ShockParam => w.2.2) := by fun_prop
  have ht : ContDiff ℝ ∞ (fun w : ShockParam =>
      triple (gasTau γ w.2.1.1 w.2.2) w.2.1.2 (exp w.2.1.1)) := by
    apply (contDiff_piLp _).mpr
    intro i
    fin_cases i
    · exact ((hs.sub hq).div_const γ).exp
    · exact hv
    · exact hq.exp
  have hu : ContDiff ℝ ∞ (fun w : ShockParam => gasState γ w.2.1.1 w.2.1.2 w.2.2) :=
    (conserved_smooth γ).comp ht
  have hf := (flux_smooth γ).comp_contDiff hu (fun w => gasState_physical hg _ _ _)
  have hi : ContDiff ℝ ∞ (fun w : ShockParam => 1/chi γ w.1) := by
    have hl : ContDiff ℝ ∞ (fun w : ShockParam => log (chi γ w.1)) :=
      (logChi_smooth hg).comp contDiff_fst
    have he : (fun w : ShockParam => 1/chi γ w.1) =
        fun w => exp (-log (chi γ w.1)) :=
      funext fun w => by rw [exp_neg,exp_log (chi_pos hg _),one_div]
    rw [he]
    exact hl.neg.exp
  exact hu.add (hi.smul hf)

theorem stateTilt_lip (hg : 1 < γ) (M : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ b ∈ Icc (0:ℝ) 1, ∀ x y : (ℝ × ℝ) × ℝ,
      ‖x‖ ≤ M → ‖y‖ ≤ M → dist (stateTilt γ b x) (stateTilt γ b y) ≤ L * dist x y := by
  obtain ⟨K,hK⟩ := (stateTilt_smooth hg).contDiffOn.exists_lipschitzOnWith
    (by decide) ((convex_Icc 0 1).prod (convex_closedBall 0 M))
    (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine ⟨(K:ℝ)+1,by positivity,?_⟩
  intro b hb x y hx hy
  have h := hK.dist_le_mul (b,x) ⟨hb,mem_closedBall_zero_iff.mpr hx⟩
    (b,y) ⟨hb,mem_closedBall_zero_iff.mpr hy⟩
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

end Glass
