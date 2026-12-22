import Paper.Defs.Euler
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! §6.2. Qualitative local inversion in the three conserved coordinates. -/
open Filter
open scoped Topology
namespace Glass

theorem local_chart {f : State → State} {u : State} (hf : ContDiffAt ℝ 1 f u)
    (hi : Function.Injective (fderiv ℝ f u)) :
    ∃ g : State → State, ContDiffAt ℝ 1 g (f u) ∧
      (∀ᶠ x in 𝓝 u, g (f x) = x) ∧ (∀ᶠ y in 𝓝 (f u), f (g y) = y) := by
  let e : State ≃L[ℝ] State :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ f u).toLinearMap hi).toContinuousLinearEquiv
  have he : HasFDerivAt f (e : State →L[ℝ] State) u :=
    (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hs := hf.hasStrictFDerivAt' he one_ne_zero
  exact ⟨hf.localInverse he one_ne_zero, hf.to_localInverse he one_ne_zero,
    hs.eventually_left_inverse, hs.eventually_right_inverse⟩

end Glass
