import Paper.Sections.LieDefs
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! §7.1. Smooth extension through zero strength and the derivative
estimate for even coefficients. -/
open Real Set Filter
open scoped ContDiff Topology
namespace Glass

theorem exprelG_pos (b : ℝ) : 0 < exprelG b := by
  unfold exprelG
  rcases eq_or_ne b 0 with rfl | h
  · rw [dslope_same,(Real.hasDerivAt_exp 0).deriv]
    exact exp_pos _
  rw [dslope_of_ne _ h,slope_def_field,sub_zero]
  rcases lt_or_gt_of_ne h with hb | hb
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (exp_lt_exp.mpr hb)) hb
  · exact div_pos (sub_pos.mpr (exp_lt_exp.mpr hb)) hb

private theorem field_dslope_smooth {f : ℝ → ℝ} (h : ∀ x, AnalyticAt ℝ f x) :
    ContDiff ℝ ∞ (dslope f 0) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · obtain ⟨p,hp⟩ := h 0
    have h' : AnalyticAt ℝ (dslope f 0) 0 := ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩
    exact h'.contDiffAt
  have h' : ContDiffAt ℝ ∞ (fun t => (f t - f 0)/t) x :=
    ((h x).contDiffAt.sub contDiffAt_const).div contDiffAt_id hx
  apply h'.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  rw [dslope_of_ne _ hy,slope_def_field,sub_zero]

theorem exprelG_smooth : ContDiff ℝ ∞ exprelG :=
  field_dslope_smooth (fun _ => analyticAt_rexp)

variable {γ : ℝ}

private theorem field_chi_analytic (hg : 1 < γ) (x : ℝ) :
    AnalyticAt ℝ (chi γ) x := by
  let R (t : ℝ) := alpha γ + (1-alpha γ) * exp t
  have hp (t : ℝ) : 0 < R t := by
    unfold R
    rw [← chi_sq hg t]
    exact pow_pos (chi_pos hg t) _
  have h : AnalyticAt ℝ R x := by unfold R; fun_prop
  have he : chi γ = fun t => exp (log (R t)/2) := by
    funext t
    rw [← log_sqrt (hp t).le,exp_log (sqrt_pos.mpr (hp t))]
    rfl
  rw [he]
  exact ((h.log (hp x)).div_const).rexp'

private theorem field_jump_analytic (hg : 1 < γ) (x : ℝ) :
    AnalyticAt ℝ (jump γ) x := by
  have hn : AnalyticAt ℝ (fun t => chi γ (-t)) x :=
    (field_chi_analytic hg (-x)).comp analyticAt_id.neg
  have hr := (hn.div (field_chi_analytic hg x) (chi_pos hg x).ne').log
    (div_pos (chi_pos hg (-x)) (chi_pos hg x))
  unfold jump
  exact (analyticAt_const.mul analyticAt_id).add (analyticAt_const.mul hr)

theorem shockFieldS_smooth (hg : 1 < γ) (ε : ℝ) : ContDiff ℝ ∞ (shockFieldS γ ε) :=
  contDiff_const.mul (field_dslope_smooth (field_jump_analytic hg))

theorem shockFieldV_smooth (hg : 1 < γ) (ε : ℝ) : ContDiff ℝ ∞ (shockFieldV γ ε) := by
  have hb : ContDiff ℝ ∞ (fun m : ℝ => -ε*m) := contDiff_const.mul contDiff_id
  have hc : ContDiff ℝ ∞ (chi γ) :=
    contDiff_iff_contDiffAt.mpr fun x => (field_chi_analytic hg x).contDiffAt
  have hj : ContDiff ℝ ∞ (jump γ) :=
    contDiff_iff_contDiffAt.mpr fun x => (field_jump_analytic hg x).contDiffAt
  have hH : ContDiff ℝ ∞ (gasLogH γ) :=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul hj)
  exact (((exprelG_smooth.comp hb).neg).div (hc.comp hb) (fun _ => (chi_pos hg _).ne')).div
    (exprelG_smooth.comp (hH.comp hb)) (fun _ => (exprelG_pos _).ne')

theorem even_rate {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (he : ∀ x, f (-x) = f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (0:ℝ) 1, |deriv f x| ≤ C*x := by
  have hd := hf.differentiable (by simp)
  have hz : deriv f 0 = 0 := by
    have ha := (hd (-0)).hasDerivAt.comp 0 (hasDerivAt_id' (0:ℝ)).neg
    have he' : f ∘ (fun t => -t) = f := funext he
    simp only [Function.comp_def,he,neg_zero] at ha
    linarith [ha.unique (hd 0).hasDerivAt]
  have h' := (contDiff_infty_iff_deriv.mp hf).2
  obtain ⟨M,hM⟩ := h'.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_Icc (0:ℝ) 1) isCompact_Icc
  refine ⟨M+1,by positivity,fun x hx => ?_⟩
  have h := hM.norm_sub_le hx (left_mem_Icc.mpr zero_le_one)
  rw [hz,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_of_nonneg hx.1] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx.1)

end Glass
