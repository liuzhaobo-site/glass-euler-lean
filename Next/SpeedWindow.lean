import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Filter Metric Set
open scoped Topology
namespace Glass

/-- One common tolerance preserves every strict speed ordering and
every specified open constraint at the unperturbed vector. -/
theorem speed_window {ι : Type*} [Fintype ι] (u : ι → ℝ) {P : (ι → ℝ) → Prop}
    (hp : ∀ᶠ v in 𝓝 u, P v) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : ι → ℝ, (∀ i, |v i-u i| < δ) →
      P v ∧ (∀ i, |v i-u i| < ε) ∧ ∀ i j, u i < u j → v i < v j := by
  have ho : ∀ᶠ v in 𝓝 u, ∀ i j, u i < u j → v i < v j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : u i < u j
    · have ht : Continuous (fun v : ι → ℝ => v i - v j) :=
        (continuous_apply i).sub (continuous_apply j)
      filter_upwards [(ht.tendsto u).eventually (gt_mem_nhds (sub_neg.mpr h))] with v hv
      intro _
      exact sub_neg.mp hv
    exact Eventually.of_forall (fun _ hn => (h hn).elim)
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp (hp.and ho)
  refine ⟨min d ε,lt_min hd he,?_⟩
  intro v hv
  have hs := h (show v ∈ ball u d from (dist_pi_lt_iff hd).mpr fun i => by
    rw [Real.dist_eq]
    exact (lt_min_iff.mp (hv i)).1)
  exact ⟨hs.1,fun i => (lt_min_iff.mp (hv i)).2,hs.2⟩

end Glass

