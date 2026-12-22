import Paper.Sections.RelativeFlux

namespace Glass

/-- Every linear observable, including its negative, gives a convex
entropy pair with the same observable applied to the physical flux. -/
theorem linear_entropy {γ : ℝ} (hg : 1 < γ) (D : State →L[ℝ] ℝ) :
    EntropyPair γ D (fun u => D (flux γ u)) := by
  refine ⟨D.contDiff.contDiffOn, D.contDiff.comp_contDiffOn (flux_smooth γ),
    D.toLinearMap.convexOn (physical_convex hg), ?_⟩
  intro u hu
  rw [(D.hasFDerivAt (x := u)).fderiv]
  exact (D.hasFDerivAt.comp u (flux_diff hu).hasFDerivAt).fderiv

end Glass
