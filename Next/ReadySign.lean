import Next.ForwardGrid
import Paper.Sections.Inverse

/-! §6.2. Transfer the joint derivative bound from the interpolated
incoming trace to both coordinates at the fixed-speed discontinuity. -/
open Set Real
namespace Glass.ForwardGrid

variable {n : ℕ} {γ c b R : ℝ} {G : ForwardGrid n c b} {a : G.Input}

set_option maxHeartbeats 600000 in
theorem Ready.sign (h : G.Ready R a) (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1/4)
    (hc : 2*c ≤ beta γ/160) (x : ℝ)
    (hp : 1/2 ≤ exp (middleInterp (G.u a.x) x).1)
    (hd : fixedStrength hg b (middleInterp (G.u a.x) x).1 (a.S x - a.z) ∈
      Icc (b/2) (2*b)) :
    let q := fun t => (middleInterp (G.u a.x) t).1
    let v := fun t => (middleInterp (G.u a.x) t).2
    let S := fun t => a.S t - a.z
    let Q := fun y => fixedLogP hg b (q y) (S y)
    let P := fun y => exp (Q y)
    let V := fun y => fixedVelocity hg b (q y) (v y) (S y)
    exp (Q x)*(beta γ/2*(-deriv a.S x)) ≤ -deriv P x ∧
      -deriv P x ≤ exp (Q x)*(2*(-deriv a.S x)) ∧
      |deriv P x| / acousticC γ (Q x) (S x) ≤ deriv V x := by
  intro q v S Q P V
  have hs : HasDerivAt S (deriv a.S x) x :=
    ((h.2.1.differentiable (by simp)) x).hasDerivAt.sub_const a.z
  have hw : deriv a.S x ≤ 0 := h.2.2.1.deriv_nonpos
  have he : ‖deriv (middleInterp (G.u a.x)) x‖ ≤ beta γ/160*b*(-deriv a.S x) := by
    refine (h.2.2.2.2.2.2.1 x).trans ?_
    rw [show -2*c*b*deriv a.S x = 2*c*b*(-deriv a.S x) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hb.le) (neg_nonneg.mpr hw)
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at he
  have hu := ((middleInterp_smooth (G.u a.x)).differentiable (by simp) x).hasDerivAt
  have hq : HasDerivAt q
      (deriv (middleInterp (G.u a.x)) x).1 x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hu
  have hv : HasDerivAt v
      (deriv (middleInterp (G.u a.x)) x).2 x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hu
  exact fixed_trace_sign hg hb hb' hq hv hs hw he.1 he.2 hp hd

end Glass.ForwardGrid
