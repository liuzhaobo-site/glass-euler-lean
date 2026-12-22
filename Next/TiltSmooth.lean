import Next.TiltStrict

open Filter Real Set Metric
open scoped Topology ContDiff
namespace Glass

theorem smooth_inverse {e : OpenPartialHomeomorph State State} {y : State}
    (hy : y ∈ e.target) (hf : ContDiffAt ℝ ∞ e (e.symm y))
    (hi : Function.Injective (fderiv ℝ e (e.symm y))) :
    ContDiffAt ℝ ∞ e.symm y := by
  let A : State ≃L[ℝ] State :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ e (e.symm y)).toLinearMap hi).toContinuousLinearEquiv
  have hA : HasFDerivAt e (A : State →L[ℝ] State) (e.symm y) :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  exact e.contDiffAt_symm hy hA hf

theorem transformed_smooth {γ b : ℝ} (hg : 1 < γ) {e : OpenPartialHomeomorph State State}
    (he : ∀ x, e x = gammaFlux γ b x) {y : State}
    (hy : y ∈ e.target) (hp : Physical γ (e.symm y))
    (hs : TiltStrict γ b e.symm y) :
    ContDiffAt ℝ ∞ (flux γ ∘ e.symm) y := by
  have hf := (flux_smooth γ).contDiffAt ((physical_open hg).mem_nhds hp)
  apply hf.comp (f := e.symm) y
  apply smooth_inverse hy
  · rw [show (e : State → State) = gammaFlux γ b from funext he]
    exact contDiffAt_id.add ((contDiffAt_const (c := 1/chi γ b)).smul hf)
  · rw [show (e : State → State) = gammaFlux γ b from funext he]
    exact gammaFlux_injective hg hp hs.1

end Glass
