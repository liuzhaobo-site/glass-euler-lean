import Next.SlabAdmissible
import Paper.Sections.ReverseLimit

/-! Use the same compactness and measurable representative argument as
ReverseLimit.trial_limit, here with actual forward rows instead of reverse tests. -/
open MeasureTheory Filter Metric Set
open scoped Topology
namespace Glass

variable {L T ρ C γ A S : ℝ} {p : State} {V : ℕ → Path}
  {K : Set (ℝ × ℝ × ℝ)} {δ B : ℕ → ℝ}

theorem slab_compact (hg : 1 < γ) (hL : 0 < L) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u})
    (hb : ∀ n, ∀ t ∈ Icc 0 T, Near L p ρ (V n t)) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hc : ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, l1 L (V n t) (V n s) ≤ C * |t-s| + a n)
    (hv : ∀ n, StripMeasurable L T (V n))
    (hK : IsCompact K) (hS : 0 ≤ S) (hd : Tendsto δ atTop (𝓝 0)) (hB : Tendsto B atTop (𝓝 0))
    (hf : ∀ n, SlabTrial γ L T (δ n) A (B n) S K (V n)) :
    ∃ (W : Path) (k : ℕ → ℕ), StrictMono k ∧ Budget L T p ρ W ∧ LipBound L T C W ∧
      Admissible γ L T W ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, l1 L (V (k n) t) (W t) < ε := by
  obtain ⟨U,k,hm,hu,hu',ht⟩ := approx_compact hL hr hb ha hc
  obtain ⟨W,hW,h⟩ := time_measurable_rep hL hu.1
  have hn (t : ℝ) (ht : t ∈ Icc 0 T) : Near L p ρ (W t) :=
    near_slice_eq (hu.2 t ht) (EventuallyEq.symm (h t ht))
  have hl : LipBound L T C W := by
    intro s hs t ht
    rw [l1_of_eq (h t ht) (h s hs)]
    exact hu' s hs t ht
  have hc' (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, l1 L (V (k n) t) (W t) < ε := by
    filter_upwards [ht ε hε] with n he t ht'
    rw [l1_of_eq (f := V (k n) t) EventuallyEq.rfl (h t ht')]
    exact he t ht'
  refine ⟨W,k,hm,⟨lip_continuous (fun t ht => (hn t ht).1) hl,hn⟩,hl,?_,hc'⟩
  have hrange (f : Profile) (h : Near L p ρ f) : ∀ᵐ x ∂dx L, f x ∈ closedBall p ρ := by
    simpa only [mem_closedBall,dist_eq_norm] using near_ae hr.le h
  apply slab_admissible (V := V ∘ k) hg hK hS (isCompact_closedBall p ρ) hk
    (fun n => ⟨hv (k n),fun t h => hrange _ (hb (k n) t h)⟩)
    ⟨hW,fun t h => hrange _ (hn t h)⟩
    (hd.comp hm.tendsto_atTop) (hB.comp hm.tendsto_atTop) (fun n => hf (k n))
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hc' ε hε] with n hz
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
  exact hz t ht

end Glass
