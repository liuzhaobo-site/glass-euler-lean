import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor

namespace Glass.Tilt

/-- A compactly supported coefficient and its derivative have a common global bound. -/
theorem compact_field {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    UniformContinuous (fderiv ℝ f) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ x, ‖f x‖ ≤ A ∧ ‖fderiv ℝ f x‖ ≤ A := by
  have hd := hf.continuous_fderiv one_ne_zero
  have hs := hk.fderiv ℝ
  obtain ⟨B,hB⟩ := hf.continuous.bounded_above_of_compact_support hk
  obtain ⟨C,hC⟩ := hd.bounded_above_of_compact_support hs
  refine ⟨hs.uniformContinuous_of_continuous hd, max 1 (max B C),
    zero_lt_one.trans_le (le_max_left _ _), fun x => ?_⟩
  exact ⟨(hB x).trans ((le_max_left B C).trans (le_max_right _ _)),
    (hC x).trans ((le_max_right B C).trans (le_max_right _ _))⟩

end Glass.Tilt
