import Next.ReadyTrace

/-! §§6.1–6.2. Allow the fixed-speed parameter to vary as well as both
incoming coordinates and the outgoing entropy when bounding the trace map. -/
noncomputable section
open Real Metric
open scoped ContDiff NNReal
namespace Glass

abbrev ShockParam := ℝ × (ℝ × ℝ) × ℝ

variable {γ : ℝ}

def outgoingPair (hg : 1 < γ) (w : ShockParam) : ℝ × ℝ :=
  (fixedLogP hg w.1 w.2.1.1 w.2.2, fixedVelocity hg w.1 w.2.1.1 w.2.1.2 w.2.2)

theorem outgoing_smooth (hg : 1 < γ) : ContDiff ℝ ∞ (outgoingPair hg) := by
  have hq : ContDiff ℝ ∞ (fun w : ShockParam => w.2.1.1) := by fun_prop
  have hv : ContDiff ℝ ∞ (fun w : ShockParam => w.2.1.2) := by fun_prop
  have hs : ContDiff ℝ ∞ (fun w : ShockParam => w.2.2) := by fun_prop
  have hl : ContDiff ℝ ∞ (fun w : ShockParam => log (chi γ w.1)) :=
    (logChi_smooth hg).comp contDiff_fst
  have hχ : ContDiff ℝ ∞ (fun w : ShockParam => chi γ w.1) := by
    have he : (fun w : ShockParam => exp (log (chi γ w.1))) = fun w => chi γ w.1 :=
      funext fun w => exp_log (chi_pos hg w.1)
    rw [← he]
    exact hl.exp
  have harg : ContDiff ℝ ∞ (fun w : ShockParam =>
      log (chi γ w.1) - log (√γ) - (1-alpha γ)*w.2.1.1 + beta γ*w.2.2) :=
    ((hl.sub contDiff_const).sub (contDiff_const.mul hq)).add (contDiff_const.mul hs)
  have hQ : ContDiff ℝ ∞ (fun w : ShockParam => fixedLogP hg w.1 w.2.1.1 w.2.2) :=
    hq.add ((speedInv_smooth hg).comp harg)
  have hV : ContDiff ℝ ∞ (fun w : ShockParam =>
      fixedVelocity hg w.1 w.2.1.1 w.2.1.2 w.2.2) :=
    hv.sub ((hQ.exp.sub hq.exp).div hχ (fun w => (chi_pos hg w.1).ne'))
  exact hQ.prodMk hV

theorem outgoing_lip (hg : 1 < γ) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (outgoingPair hg) (closedBall 0 R) :=
  (outgoing_smooth hg).contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall _ _) (isCompact_closedBall _ _)

end Glass
