import Paper.Sections.SliceLimit
import Paper.Sections.Travel

/-! Closedness of the terminal constraint under strong spatial L¹ convergence. -/
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass

theorem terminal_closed {L ρ : ℝ} {p : State} {A : Set State}
    (hL : 0 < L) (hr : 0 < ρ) (ha : IsClosed A) {F : ℕ → Profile} {f : Profile}
    (hn : ∀ n, Near L p ρ (F n)) (hf : Near L p ρ f)
    (ht : Tendsto (fun n => l1 L (F n) f) atTop (𝓝 0))
    (hq : ∀ n, ∃ q ∈ A, SliceEq L (F n) (const q)) :
    ∃ q ∈ A ∩ Metric.closedBall p ρ, SliceEq L f (const q) := by
  choose q hA he using hq
  have hμ : dx L univ ≠ 0 := by
    rw [dx, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hL).ne'
  have hb (n : ℕ) : q n ∈ A ∩ closedBall p ρ := by
    have hx : ∀ᵐ x ∂dx L, F n x = q n := he n
    obtain ⟨x,_,hx',hn'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hμ
      (ae_restrict_of_ae (hx.and (near_ae hr.le (hn n))))
    rw [hx'] at hn'
    exact ⟨hA n, mem_closedBall.mpr (by rwa [dist_eq_norm])⟩
  obtain ⟨v,hv,hlim⟩ := along_limit ((isCompact_closedBall p ρ).inter_left ha) q hb
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have hconst : Tendsto (fun n => l1 L (const (q n)) (const v)) along (𝓝 0) := by
    simp only [l1, const, integral_const, smul_eq_mul]
    simpa only [sub_self, norm_zero, mul_zero] using
      (hlim.sub (tendsto_const_nhds (x := v))).norm.const_mul ((dx L).real univ)
  have hd := l1_tendsto (G := fun n => const (q n)) (g := const v)
    (fun n => (hn n).1) (fun _ => integrable_const _) hf.1 (integrable_const _)
    (ht.mono_left along_le) hconst
  have hz (n : ℕ) : l1 L (F n) (const (q n)) = 0 := by
    rw [l1_of_eq (he n) (show SliceEq L (const (q n)) (const (q n)) from EventuallyEq.rfl)]
    simp [l1]
  have hzero : Tendsto (fun n => l1 L (F n) (const (q n))) along (𝓝 0) := by
    simp only [hz]
    exact tendsto_const_nhds
  exact ⟨v,hv,l1_zero_eq hf.1 (integrable_const _) (tendsto_nhds_unique hd hzero)⟩

end Glass
