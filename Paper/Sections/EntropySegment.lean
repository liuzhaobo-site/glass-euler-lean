import Paper.Sections.Fixed
import Mathlib.Topology.MetricSpace.Thickening

/-! Intermediate entropy levels and uniform neighbourhoods of physical states. -/
open Set Metric
namespace Glass

theorem entropy_between {γ : ℝ} (hg : 1 < γ) {p u v : State} {r h : ℝ}
    (hu : Physical γ u) (hv : Physical γ v) (ha : ‖u-p‖ ≤ r) (hb : ‖v-p‖ ≤ r)
    (hh : h ∈ Icc (entropy γ u) (entropy γ v)) :
    ∃ w, Physical γ w ∧ ‖w-p‖ ≤ r ∧ entropy γ w = h := by
  let D := {w | Physical γ w} ∩ closedBall p r
  have hd : Convex ℝ D := (physical_convex hg).inter (convex_closedBall p r)
  have hu' : u ∈ D := ⟨hu,by rwa [mem_closedBall,dist_eq_norm]⟩
  have hv' : v ∈ D := ⟨hv,by rwa [mem_closedBall,dist_eq_norm]⟩
  have hc : ContinuousOn (entropy γ) D := (entropy_smooth hg).continuousOn.mono inter_subset_left
  obtain ⟨w,hw,he⟩ := hd.isPreconnected.intermediate_value hu' hv' hc hh
  exact ⟨w,hw.1,by simpa only [mem_closedBall,dist_eq_norm] using hw.2,he⟩

theorem compact_collar {γ : ℝ} (hg : 1 < γ) {K : Set State} (hK : IsCompact K)
    (hk : K ⊆ {u | Physical γ u}) :
    ∃ (D : Set State) (r : ℝ), 0 < r ∧ IsCompact D ∧ D ⊆ {u | Physical γ u} ∧
      ∀ p ∈ K, closedBall p r ⊆ D := by
  obtain ⟨r,hr,hs⟩ := hK.exists_cthickening_subset_open (physical_open hg) hk
  exact ⟨cthickening r K,r,hr,hK.cthickening,hs,fun _ hp => closedBall_subset_cthickening hp r⟩

end Glass
