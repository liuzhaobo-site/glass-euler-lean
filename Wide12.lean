import Record12
import Next.RecordedTracking
import Paper.Main

open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.New12

theorem recorded_subsequence12 {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L A V W H M S : ℝ} {p : State} {F : ℕ → Path}
      {δ B : ℕ → ℝ} {f : Profile},
      0 < L → 0 < H → 0 ≤ S → 0 ≤ W → closedBall p (2*(C*H)) ⊆ {u | Physical γ u} →
      Tendsto δ atTop (𝓝 0) → Tendsto B atTop (𝓝 0) →
      (∀ n, 0 ≤ B n) → (∀ n, M + B n ≤ H) →
      (∀ n, AnchoredTrial γ L 8 (δ n) M (B n) S K p (F n)) →
      (∀ n, RecordedTrial γ L A V W (B n) p (F n)) →
      Integrable f (dx L) → Tendsto (fun n => l1 L (F n 0) f) atTop (𝓝 0) →
      ∃ U : Path, Budget L 8 p (2*(C*H)) U ∧ LipBound L 8 (C*H*S) U ∧
        Admissible γ L 8 U ∧ SliceEq L (U 0) f ∧ IntervalTracking γ L A V U p ∧
        ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
          ∀ t ∈ Icc 0 8, l1 L (F (k n) t) (U t) < ε := by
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
  refine ⟨U,hu',?_,had,h₀ _ hi hinit,?_,k,hk',ht⟩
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

end Glass.New12

namespace Glass.New12
theorem wider_agree12 {U W : Path} {F : ℕ → Path} (t : ℝ) (ht : t ∈ Icc 0 8)
    (hi : Integrable (U t) (dx 4)) (hw : Integrable (W t) (dx 6))
    (hf : ∀ n, Integrable (F n t) (dx 6))
    (h₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s ∈ Icc 0 8, l1 4 (F n s) (U s) < ε)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s ∈ Icc 0 8, l1 6 (F n s) (W s) < ε) :
    SliceEq 4 (U t) (W t) := by
  have hm : dx 4 ≤ dx 6 :=
    Measure.restrict_mono_set _ (Ioo_subset_Ioo_right (by norm_num : (4:ℝ) ≤ 6))
  refine l1_zero_eq hi (hw.mono_measure hm) (le_antisymm ?_ (l1_nonneg _ _ _))
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,ha,hb⟩ := ((h₁ (ε/2) (by positivity)).and (h₂ (ε/2) (by positivity))).exists
  have hc : l1 4 (F n t) (W t) ≤ l1 6 (F n t) (W t) :=
    integral_mono_measure hm (ae_of_all _ fun _ => norm_nonneg _) ((hf n).sub hw).norm
  refine (l1_tri hi ((hf n).mono_measure hm) (hw.mono_measure hm)).trans ?_
  rw [l1_swap 4 (U t)]
  linarith only [ha t ht,hb t ht,hc]

theorem wide_compact {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A V W H M S : ℝ} {p : State} {F : ℕ → Path}
      {δ B : ℕ → ℝ} {f : Profile},
      0 < H → 0 ≤ S → 0 ≤ W → closedBall p (2*(C*H)) ⊆ {u | Physical γ u} →
      Tendsto δ atTop (𝓝 0) → Tendsto B atTop (𝓝 0) →
      (∀ n, 0 ≤ B n) → (∀ n, M + B n ≤ H) →
      (∀ n L, AnchoredTrial γ L 8 (δ n) M (B n) S K p (F n)) →
      (∀ n, RecordedTrial γ 4 A V W (B n) p (F n)) →
      Integrable f (dx 4) → Tendsto (fun n => l1 4 (F n 0) f) atTop (𝓝 0) →
      ∃ U Y : Path, Budget 4 8 p (2*(C*H)) U ∧ LipBound 4 8 (C*H*S) U ∧
        Admissible γ 4 8 U ∧ SliceEq 4 (U 0) f ∧ IntervalTracking γ 4 A V U p ∧
        Admissible γ 6 8 Y ∧ Budget 6 8 p (2*(C*H)) Y ∧
        (∀ t ∈ Icc 0 8, SliceEq 4 (U t) (Y t)) ∧
        ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
          ∀ t ∈ Icc 0 8, l1 6 (F (k n) t) (Y t) < ε := by
  obtain ⟨D,hD,inner⟩ := recorded_subsequence12 hg hK
  obtain ⟨E,hE,outer⟩ := anchored_compact hg hK
  obtain ⟨_,_,est⟩ := anchored_estimates hg hK
  let C := max D E
  refine ⟨C,hD.trans_le (le_max_left _ _),?_⟩
  intro A V W H M S p F δ B f hH hS hW hk hδ hB hb hm ha hr hi hinit
  have ht : (0:ℝ) < 8 := by norm_num
  have hd := mul_le_mul_of_nonneg_right (show D ≤ C from le_max_left _ _) hH.le
  have hd' := mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ 2 by norm_num)
  have he := mul_le_mul_of_nonneg_right (show E ≤ C from le_max_right _ _) hH.le
  have he' := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2 by norm_num)
  obtain ⟨U,hu,hl,had,h₀,hrec,k,hk',hu'⟩ := inner (by norm_num : (0:ℝ) < 4) hH hS hW
    ((closedBall_subset_closedBall hd').trans hk) hδ hB hb hm (fun n => ha n 4) hr hi hinit
  obtain ⟨Y,l,hl',hy,_,hyad,_,hy'⟩ := outer (V := F ∘ k) (by norm_num : (0:ℝ) < 6) ht hH hS
    ((closedBall_subset_closedBall he').trans hk) (hδ.comp hk'.tendsto_atTop)
    (hB.comp hk'.tendsto_atTop) (fun n => hm (k n)) (fun n => ha (k n) 6)
  refine ⟨U,Y,budget_mono hu hd',?_,had,h₀,hrec,hyad,budget_mono hy he',?_,
    k ∘ l,hk'.comp hl',hy'⟩
  · intro s hs t ht'
    exact (hl s hs t ht').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd hS) (abs_nonneg _))
  intro t ht'
  exact wider_agree12 (F := F ∘ (k ∘ l)) t ht' (hu.2 t ht').1 (hy.2 t ht').1
    (fun n => ((est ht hS (hm (k (l n))) (ha (k (l n)) 6)).1.2 t ht').1)
    (fun ε hε => hl'.tendsto_atTop.eventually (hu' ε hε)) hy'
end Glass.New12
