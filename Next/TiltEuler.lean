import Next.TiltDeviation
import Paper.Sections.Characteristics

/-! §6.2. The physical equations with stationary entropy give all three
Euler conservation laws on the smooth side of the shock. -/
open Real
namespace Glass.Tilt

variable {γ : ℝ}

private theorem tangent_cancel {q v S qt vt qx vx : ℝ} (hg : 1 < γ)
    (hP : exp q * qx = -vt)
    (hV : vx = -(exp q * qt) / (acousticC γ q S)^2) :
    gasTangent γ q v S qt vt 0 +
      triple (-vx) (exp q * qx) (exp q * qx * v + exp q * vx) = 0 := by
  have ht : 0 < gasTau γ q S := exp_pos _
  have hγ : 0 < γ := zero_lt_one.trans hg
  have hn : 0 < γ - 1 := sub_pos.mpr hg
  have hx : vx = gasTau γ q S * ((0-qt)/γ) := by
    rw [hV,acousticC_eq hg,sq_sqrt (by positivity)]
    field_simp
    ring
  rw [hP,hx]
  ext i
  fin_cases i
  · exact add_neg_cancel _
  · exact add_neg_cancel _
  · change (exp q * qt * gasTau γ q S + exp q * (gasTau γ q S * ((0-qt)/γ))) /
        (γ-1) + v * vt + (-vt * v + exp q * (gasTau γ q S * ((0-qt)/γ))) = 0
    field_simp
    ring

theorem AcousticAt.euler {q v : Plane → ℝ} {S : ℝ → ℝ} {p : Plane}
    (hg : 1 < γ) (he : AcousticAt γ q v S p) :
    deriv (fun u => gasState γ (q (u,p.1)) (v (u,p.1)) (S p.1)) p.2 +
      deriv (fun y => flux γ (gasState γ (q (p.2,y)) (v (p.2,y)) (S y))) p.1 = 0 := by
  obtain ⟨hq,hv,_,hP,hV⟩ := he
  have dt (f : Plane → ℝ) (h : DifferentiableAt ℝ f (p.2,p.1)) :
      DifferentiableAt ℝ (fun u => f (u,p.1)) p.2 :=
    (h.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_id' p.2).prodMk (hasDerivAt_const p.2 p.1))).differentiableAt
  have dx (f : Plane → ℝ) (h : DifferentiableAt ℝ f (p.2,p.1)) :
      DifferentiableAt ℝ (fun y => f (p.2,y)) p.1 :=
    (h.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_const p.1 p.2).prodMk (hasDerivAt_id' p.1))).differentiableAt
  rw [(gasState_deriv (dt q hq).hasDerivAt (dt v hv).hasDerivAt
    (hasDerivAt_const p.2 (S p.1)) γ).deriv,
    (flux_curve_deriv hg (dx q hq).hasDerivAt (dx v hv).hasDerivAt S).deriv]
  rw [(dx q hq).hasDerivAt.exp.deriv] at hP
  rw [(dt q hq).hasDerivAt.exp.deriv] at hV
  exact tangent_cancel hg hP hV

end Glass.Tilt
