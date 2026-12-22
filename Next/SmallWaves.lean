import Next.SpaceWave

open Filter Metric
open scoped Topology

namespace Glass

/-- A single amplitude square keeps the endpoints of all two-wave paths
within a prescribed distance of their initial states in a compact set. -/
theorem small_waves {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j : Fin 3, ∀ p ∈ K, ∀ x y : ℝ, |x| ≤ r → |y| ≤ r →
      ‖spaceWave γ j y (spaceWave γ i x p) - p‖ ≤ δ := by
  have he : ∀ᶠ a : ℝ × ℝ in 𝓝 (0,0), ∀ i j : Fin 3, ∀ p ∈ K,
      ‖spaceWave γ j a.2 (spaceWave γ i a.1 p) - p‖ < δ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    refine hK.eventually_forall_of_forall_eventually ?_
    intro p _
    have hx : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1.1) := by fun_prop
    have hy : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1.2) := by fun_prop
    have hi := (spaceWave_smooth hg i).continuous.comp (hx.prodMk continuous_snd)
    have hj := (spaceWave_smooth hg j).continuous.comp (hy.prodMk hi)
    refine ((hj.sub continuous_snd).norm.continuousAt).eventually (gt_mem_nhds ?_)
    change ‖spaceWave γ j 0 (spaceWave γ i 0 p) - p‖ < δ
    rwa [spaceWave_zero hg, spaceWave_zero hg, sub_self, norm_zero]
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp he
  refine ⟨r,hr,?_⟩
  intro i j p hp x y hx hy
  have hxy : (x,y) ∈ closedBall ((0,0) : ℝ × ℝ) r := by
    simp only [mem_closedBall, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_le hx hy
  exact (h hxy i j p hp).le

end Glass
