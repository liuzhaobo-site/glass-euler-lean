import Next.TiltLocalInverse

/-! §6.2. Regularity at a specified point of the inverse chart. -/
namespace Glass

theorem chart_regular {e : OpenPartialHomeomorph State State} {y : State}
    (hy : y ∈ e.target) (hf : ContDiffAt ℝ 1 e (e.symm y))
    (hi : Function.Injective (fderiv ℝ e (e.symm y))) :
    ContDiffAt ℝ 1 e.symm y := by
  let A : State ≃L[ℝ] State :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ e (e.symm y)).toLinearMap hi).toContinuousLinearEquiv
  have hA : HasFDerivAt e (A : State →L[ℝ] State) (e.symm y) :=
    (hf.differentiableAt one_ne_zero).hasFDerivAt
  exact e.contDiffAt_symm hy hA hf

end Glass
