import Next.AnchoredCompact
import Next.RecordedTracking
import Paper.Main

open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass

theorem recorded_compact {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L A V W H M S : ℝ} {p : State} {F : ℕ → Path}
      {δ B : ℕ → ℝ} {f : Profile},
      0 < L → 0 < H → 0 ≤ S → 0 ≤ W → closedBall p (2*(C*H)) ⊆ {u | Physical γ u} →
      Tendsto δ atTop (𝓝 0) → Tendsto B atTop (𝓝 0) →
      (∀ n, 0 ≤ B n) → (∀ n, M + B n ≤ H) →
      (∀ n, AnchoredTrial γ L 8 (δ n) M (B n) S K p (F n)) →
      (∀ n, RecordedTrial γ L A V W (B n) p (F n)) →
      Integrable f (dx L) → Tendsto (fun n => l1 L (F n 0) f) atTop (𝓝 0) →
      ∃ U : Path, Budget L 8 p (2*(C*H)) U ∧ LipBound L 8 (C*H*S) U ∧
        Admissible γ L 8 U ∧ SliceEq L (U 0) f ∧ IntervalTracking γ L A V U p := by
  obtain ⟨D,hD,hd⟩ := anchored_compact hg hK
  obtain ⟨E,hE,he⟩ := anchored_estimates hg hK
  let C := max D E
  have hC : 0 < C := hD.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro L A V W H M S p F δ B f hL hH hS hW hk hδ hB hb hm ha hr hi hinit
  have h₈ : (0:ℝ) < 8 := by norm_num
  have hD' := mul_le_mul_of_nonneg_right (show D ≤ C from le_max_left _ _) hH.le
  have hE' := mul_le_mul_of_nonneg_right (show E ≤ C from le_max_right _ _) hH.le
  have hD₂ := mul_le_mul_of_nonneg_left hD' (show (0:ℝ) ≤ 2 by norm_num)
  have hE₂ := mul_le_mul_of_nonneg_left hE' (show (0:ℝ) ≤ 2 by norm_num)
  obtain ⟨U,k,hk',hu,hl,had,h₀,ht⟩ := hd hL h₈ hH hS
    ((closedBall_subset_closedBall hD₂).trans hk) hδ hB hm ha
  have hu' := budget_mono hu hD₂
  refine ⟨U,hu',?_,had,h₀ _ hi hinit,?_⟩
  · intro s hs t ht'
    exact (hl s hs t ht').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD' hS) (abs_nonneg _))
  refine recorded_tracking (F := F ∘ k) (B := B ∘ k) hg hL (by positivity) hk hW
    (fun n => hb (k n)) (hB.comp hk'.tendsto_atTop) hu'.2
    (fun n => (budget_mono (he h₈ hS (hm (k n)) (ha (k n))).1 hE₂).2)
    ?_ (fun n => hr (k n))
  intro t ht'
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht ε hε] with n hx
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
  exact hx t ht'

end Glass
