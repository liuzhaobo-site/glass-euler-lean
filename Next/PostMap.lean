import Next.TraceCode
import Next.GammaLoss

/-! §6.2. Smooth transmitted state and tilted conserved variable
as functions of the four shock parameters. -/
noncomputable section
open Real
open scoped ContDiff
namespace Glass

variable {γ : ℝ}

def postMap (hg : 1 < γ) (w : ShockParam) :=
  transmittedState hg w.1 w.2.1 w.2.2

def tiltMap (hg : 1 < γ) (w : ShockParam) :=
  gammaFlux γ w.1 (postMap hg w)

theorem post_smooth (hg : 1 < γ) : ContDiff ℝ ∞ (postMap hg) := by
  have h := outgoing_smooth hg
  have hs : ContDiff ℝ ∞ (fun w : ShockParam => w.2.2) := contDiff_snd.snd
  have ht : ContDiff ℝ ∞ (fun w : ShockParam =>
      triple (gasTau γ (outgoingPair hg w).1 w.2.2) (outgoingPair hg w).2
        (exp (outgoingPair hg w).1)) := by
    apply (contDiff_piLp _).mpr
    intro i
    fin_cases i
    · exact ((hs.sub h.fst).div_const γ).exp
    · exact h.snd
    · exact h.fst.exp
  exact (conserved_smooth γ).comp ht

theorem tilt_smooth (hg : 1 < γ) : ContDiff ℝ ∞ (tiltMap hg) := by
  have hl : ContDiff ℝ ∞ (fun w : ShockParam => log (chi γ w.1)) :=
    (logChi_smooth hg).comp contDiff_fst
  have he : tiltMap hg = fun w =>
      exp (-log (chi γ w.1)) • (traceCode hg w).2.1 := by
    funext w
    rw [tiltMap, gammaFlux_eq hg, postMap, normal_fixed, exp_neg, exp_log (chi_pos hg _), one_div]
    rfl
  rw [he]
  exact hl.neg.exp.smul (code_smooth hg).snd.fst

end Glass
