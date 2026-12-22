import Paper.Sections.Moving
import Paper.Sections.WeakClosed
import Paper.Sections.TimeLip

open Set Filter MeasureTheory Metric
open scoped Topology
namespace Glass

variable {γ L ρ : ℝ} {p : State}

/-- Compactness and closedness on each finite strip. The limit is a jointly
measurable representative without any loss in the slice-wise budget. -/
theorem compact_paths (hg : 1 < γ) (hp : Physical γ p) :
    ∃ r : ℝ, 0 < r ∧ ∀ L ρ : ℝ, 0 < L → 0 < ρ → ρ ≤ r →
      PathCompact γ L p ρ ∧ ReachClosed γ L p ρ := by
  obtain ⟨a,C,ha,_,hl⟩ := time_lip hg hp
  obtain ⟨b,hb,hk⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds (show p ∈ {u | Physical γ u} from hp))
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro L ρ hL hr hρ
  have hk' : closedBall p ρ ⊆ {u | Physical γ u} :=
    (closedBall_subset_closedBall (le_min_iff.mp hρ).2).trans hk
  suffices hc : PathCompact γ L p ρ from ⟨hc,closed_of_compact hg hL hr hk' hc⟩
  intro T hT V hv hB
  have hc (n : ℕ) : LipBound L T (C * ρ) (V n) :=
    hl L T ρ hL hT hr (le_min_iff.mp hρ).1 _ (hv n) (hB n)
  obtain ⟨U,k,hm,hu,hu',ht⟩ := budget_compact hL hr hB hc
  have hval {W : Path} (h : Budget L T p ρ W) (t : ℝ) (h' : t ∈ Icc 0 T) :
      ∀ᵐ x ∂dx L, W t x ∈ closedBall p ρ := by
    filter_upwards [near_ae hr.le (h.2 t h')] with x hx
    rwa [mem_closedBall,dist_eq_norm]
  have hlim (t : ℝ) (h : t ∈ Icc 0 T) :
      Tendsto (fun n => l1 L (V (k n) t) (U t)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [ht ε he] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
    exact hn t h
  obtain ⟨W,hw,he⟩ := admissible_closed hg hL hT (isCompact_closedBall p ρ) hk'
    (V := V ∘ k) (fun n => hv (k n)) (fun n => hval (hB (k n))) (fun n => (hB (k n)).1)
    (hval hu) hu.1 hlim
  have hn (t : ℝ) (h : t ∈ Icc 0 T) : Near L p ρ (W t) :=
    near_slice_eq (hu.2 t h) (EventuallyEq.symm (he t h))
  have hw' : LipBound L T (C * ρ) W := by
    intro s hs t ht
    rw [l1_of_eq (he t ht) (he s hs)]
    exact hu' s hs t ht
  refine ⟨W,k,hm,hw,⟨lip_continuous (fun t h => (hn t h).1) hw',hn⟩,?_⟩
  intro ε hε
  filter_upwards [ht ε hε] with n hn t h
  rw [l1_of_eq (f' := V (k n) t) EventuallyEq.rfl (he t h)]
  exact hn t h

theorem attained (hg : 1 < γ) (hp : Physical γ p) :
    ∃ r : ℝ, 0 < r ∧ ∀ L ρ δ : ℝ, 0 < L → 0 < ρ → ρ ≤ r → 0 < δ → δ ≤ r →
      ((FreeTimes γ L p ρ δ).Nonempty →
        IsLeast (FreeTimes γ L p ρ δ) (sInf (FreeTimes γ L p ρ δ))) ∧
      (∀ q, (FixedTimes γ L p ρ δ q).Nonempty →
        IsLeast (FixedTimes γ L p ρ δ q) (sInf (FixedTimes γ L p ρ δ q))) ∧
      (∀ u v, u ≠ v → (PairTimes γ L p ρ u v).Nonempty →
        IsLeast (PairTimes γ L p ρ u v) (sInf (PairTimes γ L p ρ u v))) := by
  obtain ⟨a,ha,h⟩ := compact_paths hg hp
  obtain ⟨b,hb,h'⟩ := minima_of_closed hg hp
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro L ρ δ hL hr hρ hd hδ
  exact h' L ρ δ hL hr (le_min_iff.mp hρ).2 hd (le_min_iff.mp hδ).2
    (h L ρ hL hr (le_min_iff.mp hρ).1).2

theorem free_min_of_termination (term : TerminationTarget)
    (hg : 1 < γ) (hp : Physical γ p) :
    ∃ c r a A : ℝ, 0 < c ∧ 0 < r ∧ 0 < a ∧ 0 < A ∧
    ∀ L ρ δ : ℝ, 0 < L → 0 < ρ → ρ ≤ r → 0 < δ → δ ≤ c*ρ →
      ComparableMin (FreeTimes γ L p ρ δ) a A (L * (1 + δ/ρ^3)) := by
  obtain ⟨c,r,a,A,hc,hr,ha,hA,hs⟩ := free_inf_of_termination term hg hp
  obtain ⟨R,hR,hm⟩ := attained hg hp
  refine ⟨min c 1,min r R,a,A,lt_min hc one_pos,lt_min hr hR,ha,hA,?_⟩
  intro L ρ δ hL hρ hr' hd hδ
  obtain ⟨hn,hl,hu⟩ := hs L ρ δ hL hρ (le_min_iff.mp hr').1 hd
    (hδ.trans (mul_le_mul_of_nonneg_right (min_le_left c 1) hρ.le))
  have hR' := (le_min_iff.mp hr').2
  have ht := hm L ρ δ hL hρ hR' hd
    (hδ.trans ((mul_le_of_le_one_left hρ.le (min_le_right c 1)).trans hR'))
  exact ⟨_,ht.1 hn,hl,hu⟩

end Glass
