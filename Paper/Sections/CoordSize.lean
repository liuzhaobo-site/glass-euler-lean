import Paper.Sections.Charts
import Paper.Sections.Reset
import Paper.Sections.EntropySegment

/-! Coordinate control on a common neighbourhood of a physical compact set. -/
open Set Metric
namespace Glass

theorem coord_size {γ : ℝ} (hg : 1 < γ) {K : Set State} (hK : IsCompact K)
    (hk : K ⊆ {u | Physical γ u}) :
    ∃ r M : ℝ, 0 < r ∧ 1 ≤ M ∧ ∀ p ∈ K, ∀ u : State, ‖u-p‖ ≤ r →
      Physical γ u ∧ |Real.log (pressure γ u)| ≤ M ∧ |u 1| ≤ M ∧ |entropy γ u| ≤ M ∧
        |Real.log (pressure γ u) - Real.log (pressure γ p)| ≤ M * ‖u-p‖ := by
  obtain ⟨D,r,hr,hD,hsub,hball⟩ := compact_collar hg hK hk
  have hq : ContDiffOn ℝ 1 (fun u => Real.log (pressure γ u)) {u | Physical γ u} :=
    ((pressure_smooth γ).log (fun _ h => h.2.ne')).of_le (by decide)
  obtain ⟨C,hC⟩ := ((hq.locallyLipschitzOn (physical_convex hg)).mono
    hsub).exists_lipschitzOnWith_of_compact hD
  obtain ⟨A,hA⟩ := hD.exists_bound_of_continuousOn (hq.continuousOn.mono hsub)
  obtain ⟨B,hB⟩ := hD.exists_bound_of_continuousOn
    (EuclideanSpace.proj 1 : State →L[ℝ] ℝ).continuous.continuousOn
  obtain ⟨E,hE⟩ := hD.exists_bound_of_continuousOn ((entropy_smooth hg).continuousOn.mono hsub)
  let M := max 1 (max A (max B (max E (C : ℝ))))
  have hM : A ≤ M ∧ B ≤ M ∧ E ≤ M ∧ (C : ℝ) ≤ M := by
    unfold M
    exact ⟨by simp,by simp,by simp,by simp⟩
  refine ⟨r,M,hr,le_max_left _ _,?_⟩
  intro p hp u hu
  have hpu := hball p hp
  have hu' := hpu (show u ∈ closedBall p r by rwa [mem_closedBall,dist_eq_norm])
  have hp' := hpu (mem_closedBall_self hr.le)
  refine ⟨hsub hu',?_,?_,?_,?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hA u hu').trans hM.1
  · rw [← Real.norm_eq_abs]
    exact (hB u hu').trans hM.2.1
  · rw [← Real.norm_eq_abs]
    exact (hE u hu').trans hM.2.2.1
  · rw [← Real.norm_eq_abs]
    exact (hC.norm_sub_le hu' hp').trans
      (mul_le_mul_of_nonneg_right hM.2.2.2 (norm_nonneg _))

end Glass
