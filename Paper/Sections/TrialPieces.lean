import Paper.Sections.TrialPicard
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.MeanValue

/-! §8.4. For a fixed finite set of cut and launch times, join solutions
of the closed-step extensions. At a switch the state is shared, while
the vector field can have different one-sided limits. -/
open Set MeasureTheory Filter
open scoped NNReal Topology

namespace Glass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b m : ℝ} {D : Finset ℝ} {f : ℝ → E → E} {K : ℝ≥0}

def TrialPieces (D : Finset ℝ) (K : ℝ≥0) (a b : ℝ) (f : ℝ → E → E) : Prop :=
  ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → (∀ q ∈ D, q ∉ Ioo s t) →
    ∃ g : ℝ → E → E, EqOn g f (Ioo s t) ∧
      (∀ r ∈ Icc s t, LipschitzWith K (g r)) ∧
      ∀ x, ContinuousOn (fun r => g r x) (Icc s t)

private theorem pieces_join (ham : a ≤ m) (hmb : m ≤ b) (hd : m ∈ D)
    {x : E} {u v : ℝ → E} {L M : ℝ≥0}
    (hx : u a = x) (hl : LipschitzOnWith L u (Icc a m))
    (hu : ∀ s ∈ Ioo a m, s ∉ D → HasDerivAt u (f s (u s)) s)
    (he : v m = u m) (hr : LipschitzOnWith M v (Icc m b))
    (hv : ∀ s ∈ Ioo m b, s ∉ D → HasDerivAt v (f s (v s)) s) :
    ∃ (w : ℝ → E) (C : ℝ≥0), w a = x ∧ LipschitzOnWith C w (Icc a b) ∧
      ∀ s ∈ Ioo a b, s ∉ D → HasDerivAt w (f s (w s)) s := by
  let w := fun s => u (min s m) + v (max s m) - v m
  have h₁ (s : ℝ) (hs : s ≤ m) : w s = u s := by
    simp [w,min_eq_left hs,max_eq_right hs]
  have h₂ (s : ℝ) (hs : m ≤ s) : w s = v s := by
    simp [w,min_eq_right hs,max_eq_left hs,he]
  have hl' : LipschitzOnWith (L * 1) (fun s => u (min s m)) (Icc a b) :=
    hl.comp (LipschitzWith.id.min_const m).lipschitzOnWith
      (fun s hs => ⟨le_min hs.1 ham,min_le_right _ _⟩)
  have hr' : LipschitzOnWith (M * 1) (fun s => v (max s m)) (Icc a b) :=
    hr.comp (LipschitzWith.id.max_const m).lipschitzOnWith
      (fun s hs => ⟨le_max_right _ _,max_le hs.2 hmb⟩)
  refine ⟨w,_,(h₁ a ham).trans hx, (hl'.add hr').sub (LipschitzWith.const (v m)).lipschitzOnWith,?_⟩
  intro s hs hs'
  rcases lt_or_gt_of_ne (show s ≠ m from fun h => hs' (h.symm ▸ hd)) with h | h
  · rw [h₁ s h.le]
    apply (hu s ⟨hs.1,h⟩ hs').congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with t ht using h₁ t (le_of_lt ht)
  · rw [h₂ s h.le]
    apply (hv s ⟨h,hs.2⟩ hs').congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with t ht using h₂ t (le_of_lt ht)

variable [CompleteSpace E]

private theorem pieces_step (hab : a ≤ b) {g : ℝ → E → E}
    (he : EqOn g f (Ioo a b)) (hl : ∀ r ∈ Icc a b, LipschitzWith K (g r))
    (hc : ∀ x, ContinuousOn (fun r => g r x) (Icc a b)) (x : E) :
    ∃ (u : ℝ → E) (L : ℝ≥0), u a = x ∧ LipschitzOnWith L u (Icc a b) ∧
      ∀ s ∈ Ioo a b, s ∉ D → HasDerivAt u (f s (u s)) s := by
  obtain ⟨Φ,hΦ,hd,_⟩ := trial_picard hab hl hc
  have hj : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ univ) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' _ K
      (fun t ht => (hl t ht).lipschitzOnWith) (fun y _ => hc y)
  have hc' : ContinuousOn (fun t => g t (Φ x t)) (Icc a b) :=
    hj.comp (continuousOn_id.prodMk (HasDerivWithinAt.continuousOn (hd x)))
      (fun t ht => ⟨ht,mem_univ _⟩)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc'
  refine ⟨Φ x,B.toNNReal,hΦ x,?_,?_⟩
  · apply (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (hd x)
    intro s hs
    exact (hB s hs).trans (Real.le_coe_toNNReal B)
  · intro s hs _
    rw [← he hs]
    exact (hd x s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

theorem trial_pieces_lipschitz (hab : a ≤ b) (hp : TrialPieces D K a b f) (x : E) :
    ∃ (u : ℝ → E) (L : ℝ≥0), u a = x ∧ LipschitzOnWith L u (Icc a b) ∧
      ∀ s ∈ Ioo a b, s ∉ D → HasDerivAt u (f s (u s)) s := by
  classical
  have aux (U : Finset ℝ) : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t →
      (∀ q ∈ D, q ∈ Ioo s t → q ∈ U) → ∀ y : E,
      ∃ (u : ℝ → E) (L : ℝ≥0), u s = y ∧ LipschitzOnWith L u (Icc s t) ∧
        ∀ r ∈ Ioo s t, r ∉ D → HasDerivAt u (f r (u r)) r := by
    induction U using Finset.induction_on with
    | empty =>
      intro s hs t ht hst hD y
      obtain ⟨g,he,hl,hc⟩ := hp s hs t ht hst
        (fun q hq h => Finset.notMem_empty q (hD q hq h))
      exact pieces_step hst.le he hl hc y
    | @insert m U _ ih =>
      intro s hs t ht hst hD y
      by_cases hm : m ∈ Ioo s t
      · have hI : m ∈ Icc a b := ⟨hs.1.trans hm.1.le,hm.2.le.trans ht.2⟩
        by_cases hd : m ∈ D
        · obtain ⟨u,L,hx,hl,hu⟩ := ih s hs m hI hm.1 (fun q hq h =>
            (Finset.mem_insert.mp (hD q hq ⟨h.1,h.2.trans hm.2⟩)).resolve_left h.2.ne) y
          obtain ⟨v,M,he,hr,hv⟩ := ih m hI t ht hm.2 (fun q hq h =>
            (Finset.mem_insert.mp (hD q hq ⟨hm.1.trans h.1,h.2⟩)).resolve_left h.1.ne') (u m)
          exact pieces_join hm.1.le hm.2.le hd hx hl hu he hr hv
        exact ih s hs t ht hst (fun q hq h =>
          (Finset.mem_insert.mp (hD q hq h)).resolve_left (fun he => hd (he ▸ hq))) y
      exact ih s hs t ht hst (fun q hq h =>
        (Finset.mem_insert.mp (hD q hq h)).resolve_left (fun he => hm (he ▸ h))) y
  rcases hab.eq_or_lt with rfl | h
  · exact ⟨fun _ => x,0,rfl,(LipschitzWith.const x).lipschitzOnWith,
      fun s hs => False.elim (lt_irrefl s (hs.2.trans hs.1))⟩
  exact aux D a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) h (fun _ hq _ => hq) x

theorem trial_pieces (hab : a ≤ b) (hp : TrialPieces D K a b f) (x : E) :
    ∃ u : ℝ → E, u a = x ∧ AbsolutelyContinuousOnInterval u a b ∧
      ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt u (f s (u s)) s := by
  obtain ⟨u,L,hx,hl,hu⟩ := trial_pieces_lipschitz hab hp x
  refine ⟨u,hx,?_,?_⟩
  · rw [← uIcc_of_le hab] at hl
    exact hl.absolutelyContinuousOnInterval
  · rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (D.finite_toSet.countable.ae_notMem volume)] with s hs hD
    exact hu s hs hD

end Glass
