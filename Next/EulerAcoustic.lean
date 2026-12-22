import Next.EulerRows

noncomputable section
open Real Filter
open scoped Topology
namespace Glass.Tilt
variable {γ : ℝ} {U : Plane → State} {p : Plane}

def logP (γ : ℝ) (U : Plane → State) (z : Plane) := log (pressure γ (U z))
def vel (U : Plane → State) (z : Plane) := U z 1

private theorem exp_logP_deriv {t : ℝ} {u : ℝ → State} {w : State}
    (hu : HasDerivAt u w t) (hp : Physical γ (u t)) :
    HasDerivAt (fun y => exp (log (pressure γ (u y))))
      (fderiv ℝ (pressure γ) (u t) w) t := by
  have hd := (pressure_diff hp).hasFDerivAt.comp_hasDerivAt t hu
  apply hd.congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hp.2)] with y hy
  exact exp_log hy

theorem SolvesAt.acoustic (hg : 1 < γ) (h : SolvesAt γ U p) {S : ℝ → ℝ}
    (hs : ContDiffAt ℝ 1 S p.1) (he : entropy γ (U (p.2,p.1)) = S p.1) :
    SmoothAt γ (logP γ U) (vel U) S p := by
  obtain ⟨hc,hp,hd⟩ := h
  have hphys := (physical_open hg).mem_nhds hp
  have hq : ContDiffAt ℝ 1 (logP γ U) (p.2,p.1) :=
    (show ContDiffAt ℝ 1 (pressure γ) (U (p.2,p.1)) from
      ((pressure_smooth γ).contDiffAt hphys).of_le (by decide)).comp (p.2,p.1) hc |>.log hp.2.ne'
  let evV : State →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hv : DifferentiableAt ℝ (vel U) (p.2,p.1) :=
    evV.differentiableAt.comp _ (hc.differentiableAt one_ne_zero)
  have hU := (hc.differentiableAt one_ne_zero).hasFDerivAt
  have ht := hU.comp_hasDerivAt p.2 ((hasDerivAt_id' p.2).prodMk (hasDerivAt_const p.2 p.1))
  have hx := hU.comp_hasDerivAt p.1 ((hasDerivAt_const p.1 p.2).prodMk (hasDerivAt_id' p.1))
  obtain ⟨_,h₁,h₂⟩ := euler_rows hg hp hd
  refine ⟨⟨hq.differentiableAt one_ne_zero,hv,hs.differentiableAt one_ne_zero,?_,?_⟩,hq,hs⟩
  · exact (exp_logP_deriv hx hp).deriv.trans (h₁.trans
      (congrArg Neg.neg (evV.hasFDerivAt.comp_hasDerivAt p.2 ht).deriv.symm))
  · have hg₀ : 0 < γ := zero_lt_one.trans hg
    have hspeed : (acousticC γ (logP γ U (p.2,p.1)) (S p.1))^2 =
        γ * pressure γ (U (p.2,p.1)) / U (p.2,p.1) 0 := by
      rw [← he, acousticC_eq hg, logP, exp_log hp.2]
      rw [show gasTau γ (log (pressure γ (U (p.2,p.1)))) (entropy γ (U (p.2,p.1))) = U (p.2,p.1) 0 from
        gasTau_of_physical hg hp.2 hp.1]
      exact Real.sq_sqrt (div_nonneg (mul_nonneg hg₀.le hp.2.le) hp.1.le)
    rw [hspeed]
    refine (evV.hasFDerivAt.comp_hasDerivAt p.1 hx).deriv.trans (h₂.trans ?_)
    exact congrArg (fun r : ℝ => -r / (γ * pressure γ (U (p.2,p.1)) / U (p.2,p.1) 0))
      (exp_logP_deriv ht hp).deriv.symm

end Glass.Tilt
