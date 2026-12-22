import TableMap12
import Tail12

/-! Fine meshes for the common trial. The principal count, mesh input
dimension, amplitude and kernel bound are fixed before this choice. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Glass.Reverse12.Weighted.RateMap

theorem mesh_choice {H M C : ℝ} {m : ℕ} (n : ℕ) (hH : 0 ≤ H) (hm : 0 < m)
    (hM : 0 < M) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop,
      let w := meshWidth 0 ((n+1)*k)
      0 < k ∧ n+1 ≤ k ∧ w ≤ routeResolution H m ∧ w ≤ 1/(m:ℝ) ∧ √w ≤ 1/(m:ℝ) ∧
      ∀ U : ℝ, U ≤ 2*1 →
        let L := (m:ℝ)^8
        let δ := tailFactor m 1 C (exp 1) M * √w
        L*m*δ ≤ M ∧ 2*L^2*m*δ*U ≤ M^2 := by
  have hs : Tendsto (fun k : ℕ => (n+1)*k) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) tendsto_id
    change i ≤ (n+1)*i
    rw [Nat.succ_mul]
    exact Nat.le_add_left _ _
  have hw : Tendsto (fun N : ℕ => meshWidth 0 N) atTop (𝓝 (0:ℝ)) := by
    simpa [meshWidth] using (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 8))
  have hw' : Tendsto (fun N : ℕ => meshWidth 0 N) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw,(eventually_gt_atTop 0).mono fun _ h => mesh_width_pos 0 h⟩
  have hp : (0:ℝ) < 1/(m:ℝ) := by positivity
  have hD : 0 ≤ tailFactor m 1 C (exp 1) M := by unfold tailFactor cellFactor; positivity
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (n+1),
    hs.eventually (eventually_resolved hH m),hs.eventually (hw.eventually (gt_mem_nhds hp)),
    hs.eventually (hw.eventually (gt_mem_nhds (pow_pos hp 2))),
    hs.eventually (hw'.eventually (fine_mesh m hM 1 _ hD))] with k hk hk' hf hu hv ht
  exact ⟨hk,hk',hf.2,hu.le,sqrt_le_iff.mpr ⟨hp.le,hv.le⟩,ht⟩


end Glass.Reverse12.Weighted.RateMap

