import Next.TiltChart
import Paper.Sections.EntropyPair

open scoped ContDiff
namespace Glass.Tilt

/-- Smoothness of the transformed flux also gives smoothness of the recovered entropy. -/
theorem chart_entropy {γ b : ℝ} {e : OpenPartialHomeomorph State State} {y : State}
    (hg : 1 < γ) (he : ∀ x, e x = gammaFlux γ b x) (hy : y ∈ e.target)
    (hp : Physical γ (e.symm y)) (hc : ContDiffAt ℝ ∞ (flux γ ∘ e.symm) y) :
    ContDiffAt ℝ ∞ e.symm y ∧ ContDiffAt ℝ ∞ (entropy γ ∘ e.symm) y := by
  have hs : ContDiffAt ℝ ∞ e.symm y := by
    refine (contDiffAt_id.sub ((contDiffAt_const (c := 1/chi γ b)).smul hc)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    change e.symm z = z - (1/chi γ b) • flux γ (e.symm z)
    apply eq_sub_iff_add_eq.mpr
    change gammaFlux γ b (e.symm z) = z
    rw [← he, e.right_inv hz]
  exact ⟨hs, ((entropy_smooth hg).contDiffAt ((physical_open hg).mem_nhds hp)).comp y hs⟩

end Glass.Tilt
