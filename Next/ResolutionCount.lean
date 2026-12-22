import Paper.Sections.LeafTable

/-! §§7–8. The slot count meets the shared-speed bound before the
evolution is constructed, including all labels with zero initial mass. -/
open Filter
open scoped Topology
namespace Glass.LeafTable

theorem eventually_count {H : ℝ} (hH : 0 ≤ H) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, (count H N n : ℝ) * (meshWidth 0 N)^3 ≤ 1/16 := by
  have hw : Tendsto (fun N : ℕ => meshWidth 0 N) atTop (𝓝 0) := by
    simpa [meshWidth] using (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 8))
  have hl : Tendsto (fun N : ℕ => (5/4)*(H+2)*meshWidth 0 N) atTop (𝓝 0) := by
    simpa using hw.const_mul ((5/4)*(H+2))
  filter_upwards [eventually_ge_atTop (n+1),
    hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))] with N hN hsmall
  have hL : count H N n = (n+1)*(10*N) + (10*N)*⌈H/meshWidth 0 N⌉₊ := by
    simp only [count,Address,Target,Comp,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [pow_succ,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (swept_card_bound hH hN hL.le)
    (mesh_width_pos 0 (by omega : 0 < N)).le).trans hsmall.le

end Glass.LeafTable
