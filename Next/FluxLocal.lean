import Paper.Sections.RelativeFlux

/-! §6.2. Local uniform operator bounds for the Euler flux Jacobian
before changing the time variable. -/
open Metric
namespace Glass

theorem flux_local {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ r M L : ℝ, 0 < r ∧ 0 < M ∧ 0 < L ∧
      (∀ x ∈ closedBall p r, Physical γ x ∧ ‖fderiv ℝ (flux γ) x‖ ≤ M) ∧
      ∀ x ∈ closedBall p r, ∀ y ∈ closedBall p r,
        ‖fderiv ℝ (flux γ) x - fderiv ℝ (flux γ) y‖ ≤ L * ‖x-y‖ := by
  obtain ⟨r,hr,hK⟩ := nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds (show p ∈ {u | Physical γ u} from hp))
  have hd : ContDiffOn ℝ 1 (fderiv ℝ (flux γ)) {u | Physical γ u} :=
    (flux_smooth γ).fderiv_of_isOpen (physical_open hg) (by decide)
  have hc := isCompact_closedBall p r
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (hd.continuousOn.mono hK)
  obtain ⟨L,hL⟩ := (hd.mono hK).exists_lipschitzOnWith (by decide) (convex_closedBall p r) hc
  refine ⟨r,|M|+1,(L : ℝ)+1,hr,by positivity,by positivity,?_,?_⟩
  · intro x hx
    exact ⟨hK hx,(hM x hx).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))⟩
  · intro x hx y hy
    exact (hL.norm_sub_le hx hy).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

end Glass
