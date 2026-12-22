import Paper.Sections.MeanLaw

/-! Cancellation of the linear flux increment at the averaged state.
The remainder gains one local oscillation factor and keeps the exact
endpoint difference, to be controlled by BV translation. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff
namespace Glass.JumpSign12
variable {γ L ρ h : ℝ} {p : State} {f g : Profile} {ψ : ℝ → ℝ}

theorem flux_local_oscillation (hg : 1 < γ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η →
    ∀ u ∈ closedBall p ρ, ∀ v ∈ closedBall p ρ, ∀ m ∈ closedBall p ρ,
    ‖m-u‖ ≤ 2*η → ‖v-u‖ ≤ 2*η →
    ‖fderiv ℝ (entropy γ) m (flux γ u - flux γ v)‖ ≤ C * η * ‖v-u‖ := by
  have hd : ContDiffOn ℝ 1 (fderiv ℝ (flux γ)) {u | Physical γ u} :=
    (flux_smooth γ).fderiv_of_isOpen (physical_open hg) (by decide)
  obtain ⟨M,hM⟩ := ((hd.locallyLipschitzOn (physical_convex hg)).mono
    hk).exists_lipschitzOnWith_of_compact (isCompact_closedBall p ρ)
  have hs : ContDiffOn ℝ 1 (fderiv ℝ (entropy γ)) {u | Physical γ u} :=
    (entropy_smooth hg).fderiv_of_isOpen (physical_open hg) (by decide)
  obtain ⟨B,hB⟩ := (isCompact_closedBall p ρ).exists_bound_of_continuousOn
    (hs.continuousOn.mono hk)
  refine ⟨(|B|+1)*(4*(M:ℝ)+1),by positivity,?_⟩
  intro η he u hu v hv m hm hm' hv'
  let S := closedBall p ρ ∩ closedBall m (4*η)
  have hS : Convex ℝ S := (convex_closedBall p ρ).inter (convex_closedBall m (4*η))
  have hu' : u ∈ S := ⟨hu, by rw [mem_closedBall, dist_comm,dist_eq_norm]; linarith⟩
  have hv'' : v ∈ S := ⟨hv, by
    rw [mem_closedBall]
    apply (dist_triangle v u m).trans
    rw [dist_comm u m, dist_eq_norm,dist_eq_norm]
    linarith⟩
  let A := fderiv ℝ (flux γ) m
  have hdiff (w : State) (hw : w ∈ S) := flux_diff (hk hw.1)
  have hb (w : State) (hw : w ∈ S) :
      ‖fderiv ℝ (flux γ) w - A‖ ≤ (M:ℝ) * (4*η) :=
    (hM.norm_sub_le hw.1 hm).trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact mem_closedBall.mp hw.2) M.coe_nonneg)
  have hr := hS.norm_image_sub_le_of_norm_fderiv_le' hdiff hb hv'' hu'
  have hz := DFunLike.congr_fun (entropy_flux_zero hg (hk hm)) (u-v)
  change fderiv ℝ (entropy γ) m (A (u-v)) = 0 at hz
  calc
    _ = ‖fderiv ℝ (entropy γ) m (flux γ u - flux γ v - A (u-v))‖ := by
      rw [map_sub _ _ (A (u-v)), hz, sub_zero]
    _ ≤ (|B|+1) * ((M:ℝ) * (4*η) * ‖u-v‖) :=
      ((fderiv ℝ (entropy γ) m).le_opNorm _).trans
        (mul_le_mul ((hB m hm).trans (by linarith [le_abs_self B])) hr
          (norm_nonneg _) (by positivity))
    _ ≤ _ := by
      rw [norm_sub_rev u v]
      have hp : 0 ≤ (|B|+1)*η*‖v-u‖ := by positivity
      linarith

end Glass.JumpSign12
