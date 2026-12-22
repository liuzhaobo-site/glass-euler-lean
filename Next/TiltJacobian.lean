import Paper.Sections.Simple
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! §6.2. The derivative with respect to the initial time is divided by
the time Jacobian along the characteristic. The coefficient of W is
(1-α)/(2P), with the factor two from the two opposite invariants. -/

open Real
namespace Glass.Tilt

variable {F J : ℝ → ℝ} {x A B W Y : ℝ}

theorem time_jacobian_within {s : Set ℝ}
    (hF : HasDerivWithinAt F (A * (F x - J x * Y)) s x)
    (hJ : HasDerivWithinAt J (-B * (W-Y) * J x) s x)
    (hp : 0 < J x) (hw : F x = W * J x) :
    HasDerivWithinAt (fun y => F y / J y) ((A + B*W) * (W-Y)) s x := by
  convert hF.fun_div hJ hp.ne' using 1
  rw [hw]
  field_simp
  ring

theorem time_jacobian
    (hF : HasDerivAt F (A * (F x - J x * Y)) x)
    (hJ : HasDerivAt J (-B * (W-Y) * J x) x)
    (hp : 0 < J x) (hw : F x = W * J x) :
    HasDerivAt (fun y => F y / J y) ((A + B*W) * (W-Y)) x :=
  hasDerivWithinAt_univ.mp
    (time_jacobian_within hF.hasDerivWithinAt hJ.hasDerivWithinAt hp hw)

variable {γ q' v' t : ℝ} {q v : ℝ → ℝ}

/-- At fixed material position, S is independent of time. -/
theorem speed_time (hg : 1 < γ) (hq : HasDerivAt q q' t) (S ε v' : ℝ) :
    let Pt := deriv (fun y => exp (q y)) t
    let c := acousticC γ (q t) S
    let W := v' + ε * Pt / c
    let Y := v' - ε * Pt / c
    let B := (1-alpha γ) / (2 * exp (q t))
    HasDerivAt (fun y => ε / acousticC γ (q y) S) (-B * (W-Y)) t := by
  dsimp only
  rw [hq.exp.deriv]
  have hc := acousticC_pos hg (q t) S
  have hd : HasDerivAt (fun y => acousticC γ (q y) S)
      ((1-alpha γ) * acousticC γ (q t) S * q') t :=
    (acousticC_deriv γ (q t) S).comp t hq
  convert (hasDerivAt_const t ε).fun_div hd hc.ne' using 1
  field_simp
  ring

theorem invariant_speed_time (hg : 1 < γ) (hq : HasDerivAt q q' t)
    (hv : HasDerivAt v v' t) (S ε : ℝ) :
    let W := deriv (fun y => zInvariant γ ε (q y) (v y) S) t
    let Y := deriv (fun y => zInvariant γ (-ε) (q y) (v y) S) t
    let B := (1-alpha γ) / (2 * exp (q t))
    HasDerivAt (fun y => ε / acousticC γ (q y) S) (-B * (W-Y)) t := by
  dsimp only
  rw [(zInvariant_deriv hg hq hv ε S).deriv,(zInvariant_deriv hg hq hv (-ε) S).deriv,
    neg_mul ε,← sub_eq_add_neg,← mul_div_assoc ε]
  exact speed_time hg hq S ε v'

end Glass.Tilt
