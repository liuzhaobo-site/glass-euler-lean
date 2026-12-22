import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A prescribed left inverse agrees locally with the smooth inverse of
the map from time and characteristic label to time and position. -/
namespace Glass.Tilt

theorem plane_inverse {f g : (ℝ × ℝ) → ℝ × ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 1 f p) (hgf : Function.LeftInverse g f)
    (hi : Function.Injective (fderiv ℝ f p)) : ContDiffAt ℝ 1 g (f p) := by
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ f p).toLinearMap hi).toContinuousLinearEquiv
  have he : HasFDerivAt f (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p :=
    (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hs := hf.hasStrictFDerivAt' he one_ne_zero
  exact (hf.to_localInverse he one_ne_zero).congr_of_eventuallyEq
    (hs.localInverse_unique (g := g) (Filter.Eventually.of_forall hgf))

end Glass.Tilt
