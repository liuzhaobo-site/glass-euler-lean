import Paper.Sections.Compatibility

/-! Uniform bounds for conjugation in a neighbourhood of a fixed state matrix. -/
open Filter Metric
open scoped Matrix.Norms.Operator Topology
namespace Glass

attribute [local instance] Glass.gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem uniform_inverse {P : GasMatrix} (hp : IsUnit P) :
    ∃ r B : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 ≤ B ∧ ∀ A : GasMatrix,
      ‖A-P‖ ≤ r → IsUnit A ∧ ‖A‖ ≤ B ∧ ‖A⁻¹‖ ≤ B := by
  have hu : {A : GasMatrix | IsUnit A} ∈ 𝓝 P := Units.isOpen.mem_nhds hp
  have hi : ContinuousAt (fun A : GasMatrix => A⁻¹) P := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (differentiableAt_inverse (𝕜 := ℝ) hp).continuousAt
  have hn : ∀ᶠ A in 𝓝 P, ‖A⁻¹‖ < ‖P⁻¹‖ + 1 :=
    hi.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨d,hd,hs⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hu hn)
  refine ⟨min d 1, max (‖P‖+1) (‖P⁻¹‖+1), lt_min hd zero_lt_one, min_le_right _ _,
    le_max_of_le_left (le_add_of_nonneg_left (norm_nonneg _)), ?_⟩
  intro A ha
  obtain ⟨ha₁,ha₂⟩ := le_min_iff.mp ha
  obtain ⟨hunit,hinv⟩ := hs (show A ∈ closedBall P d by rwa [mem_closedBall, dist_eq_norm])
  refine ⟨hunit, le_max_of_le_left ?_, le_max_of_le_right (le_of_lt hinv)⟩
  linarith [norm_sub_norm_le A P]

end Glass
