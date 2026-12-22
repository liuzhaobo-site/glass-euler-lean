import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Normed.Module.FiniteDimension

open ContinuousLinearMap

namespace Glass.Tilt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous time and label derivatives give the joint differential on an open strip. -/
theorem two_partial {f g d : ℝ × ℝ → E} {s : Set (ℝ × ℝ)}
    (hs : IsOpen s) (hg : ContinuousOn g s) (hd : ContinuousOn d s)
    (ht : ∀ p ∈ s, HasDerivAt (fun t => f (t,p.2)) (g p) p.1)
    (hx : ∀ p ∈ s, HasDerivAt (fun x => f (p.1,x)) (d p) p.2) :
    ∀ p ∈ s, ContDiffAt ℝ 1 f p ∧ ∀ v : ℝ × ℝ, fderiv ℝ f p v = v.1 • g p + v.2 • d p := by
  let D := fun p => (toSpanSingleton ℝ (g p)).coprod (toSpanSingleton ℝ (d p))
  have hD : ∀ p ∈ s, HasFDerivAt f (D p) p := by
    intro p hp
    apply HasStrictFDerivAt.hasFDerivAt
    apply hasStrictFDerivAt_uncurry_coprod (f := fun t x => f (t,x))
      (f₁ := fun t x => toSpanSingleton ℝ (g (t,x)))
      (f₂ := fun t x => toSpanSingleton ℝ (d (t,x)))
    · filter_upwards [hs.mem_nhds hp] with q hq using (ht q hq).hasFDerivAt
    · filter_upwards [hs.mem_nhds hp] with q hq using (hx q hq).hasFDerivAt
    · exact continuousAt_clm_apply.mpr fun t => (hg.continuousAt (hs.mem_nhds hp)).const_smul t
    · exact continuousAt_clm_apply.mpr fun x => (hd.continuousAt (hs.mem_nhds hp)).const_smul x
  have hc : ContinuousOn D s := continuousOn_clm_apply.mpr fun v =>
    (hg.const_smul v.1).add (hd.const_smul v.2)
  have hu : ContDiffOn ℝ 1 f s := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hs).mpr ⟨?_, ?_, ?_⟩
    · exact fun p hp => (hD p hp).differentiableAt.differentiableWithinAt
    · simp
    · exact contDiffOn_zero.mpr (hc.congr fun p hp => (hD p hp).fderiv)
  intro p hp
  refine ⟨hu.contDiffAt (hs.mem_nhds hp), fun v => ?_⟩
  rw [(hD p hp).fderiv]
  rfl

end Glass.Tilt
