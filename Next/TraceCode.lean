import Next.FixedRH
import Next.TraceUniform
import Paper.Sections.Charts

open Real Metric
open scoped ContDiff NNReal
noncomputable section
namespace Glass

variable {γ : ℝ}

def incidentMap (hg : 1 < γ) (x : ShockParam) :=
  incidentState hg x.1 x.2.1 x.2.2

def traceCode (hg : 1 < γ) (x : ShockParam) : State × State × ℝ :=
  (incidentMap hg x, normalFlux γ x.1 (incidentMap hg x), chi γ x.1 * entropy γ (incidentMap hg x))

theorem incident_map_smooth (hg : 1 < γ) :
    ContDiff ℝ ∞ (fun x : ShockParam => incidentEntropy hg x.1 x.2.1.1 x.2.2) := by
  have hQ := (outgoing_smooth hg).fst
  have hq : ContDiff ℝ ∞ (fun x : ShockParam => x.2.1.1) := by fun_prop
  have hd : ContDiff ℝ ∞ (fun x : ShockParam => fixedStrength hg x.1 x.2.1.1 x.2.2) := by
    have h := hQ.sub hq
    simpa only [outgoingPair,fixedLogP,Pi.sub_def,add_sub_cancel_left] using h
  have hj : ContDiff ℝ ∞ (jump γ) := by
    have he : jump γ = fun z => (γ+1)*z + 2*γ*(log (chi γ (-z)) - log (chi γ z)) := by
      funext z
      rw [jump, log_div (chi_pos hg _).ne' (chi_pos hg _).ne']
    rw [he]
    exact (contDiff_const.mul contDiff_id).add
      (contDiff_const.mul (((logChi_smooth hg).comp contDiff_id.neg).sub (logChi_smooth hg)))
  exact contDiff_snd.snd.sub (hj.comp hd)

private theorem triple_regular {f g h : ShockParam → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun x => triple (f x) (g x) (h x)) := by
  apply (contDiff_piLp _).mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

theorem code_smooth (hg : 1 < γ) : ContDiff ℝ ∞ (traceCode hg) := by
  have hS := incident_map_smooth hg
  have hq : ContDiff ℝ ∞ (fun x : ShockParam => x.2.1.1) := by fun_prop
  have hv : ContDiff ℝ ∞ (fun x : ShockParam => x.2.1.2) := by fun_prop
  have hχ : ContDiff ℝ ∞ (fun x : ShockParam => chi γ x.1) := by
    have hl : ContDiff ℝ ∞ (fun x : ShockParam => log (chi γ x.1)) :=
      (logChi_smooth hg).comp contDiff_fst
    have hx : (fun x : ShockParam => exp (log (chi γ x.1))) = fun x => chi γ x.1 :=
      funext fun x => exp_log (chi_pos hg x.1)
    rw [← hx]
    exact hl.exp
  have hu : ContDiff ℝ ∞ (incidentMap hg) :=
    (conserved_smooth γ).comp
      (triple_regular (((hS.sub hq).div_const γ).exp) hv hq.exp)
  have hf : ContDiff ℝ ∞ (fun x => flux γ (incidentMap hg x)) := by
    simp only [incidentMap,incidentState,gasState_flux hg]
    exact triple_regular hv.neg hq.exp (hq.exp.mul hv)
  have he : ContDiff ℝ ∞ (fun x => entropy γ (incidentMap hg x)) := by
    simp only [incidentMap,incidentState,gasState_entropy hg]
    exact hS
  exact hu.prodMk ((hf.add (hχ.smul hu)).prodMk (hχ.mul he))

theorem code_lip (hg : 1 < γ) (M : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (traceCode hg) (closedBall 0 M) :=
  (code_smooth hg).contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall _ _) (isCompact_closedBall _ _)

end Glass
