import Paper.Sections.TrialPieces
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! §8.4. Measurability and domination for the field evaluated on a
continuous path. At the finitely many switches the field itself may differ
from either continuous extension. Include the actual values in the bound. -/
open Set MeasureTheory Filter
open scoped NNReal
namespace Glass.TrialPieces

variable {E : Type*} [NormedAddCommGroup E] {K : ℝ≥0} {D : Finset ℝ}
  {a b : ℝ} {f : ℝ → E → E} {v : ℝ → E}

private def Along (K : ℝ≥0) (f : ℝ → E → E) (v : ℝ → E) (S : Set ℝ) : Prop :=
  IntegrableOn (fun s => f s (v s)) S ∧
    (∀ᵐ s ∂volume.restrict S, LipschitzWith K (f s)) ∧
    ∃ M : ℝ, ∀ s ∈ S, ‖f s (v s)‖ ≤ M

private theorem Along.union {S T : Set ℝ} (hS : Along K f v S) (hT : Along K f v T) :
    Along K f v (S ∪ T) := by
  obtain ⟨hi,hl,M,hM⟩ := hS
  obtain ⟨hi',hl',M',hM'⟩ := hT
  refine ⟨hi.union hi',(ae_restrict_union_iff _ _ _).mpr ⟨hl,hl'⟩,max M M',?_⟩
  rintro s (hs|hs)
  · exact (hM s hs).trans (le_max_left _ _)
  · exact (hM' s hs).trans (le_max_right _ _)

private theorem along_step {g : ℝ → E → E} (hv : ContinuousOn v (Icc a b))
    (he : EqOn g f (Ioo a b)) (hl : ∀ r ∈ Icc a b, LipschitzWith K (g r))
    (hc : ∀ x, ContinuousOn (fun r => g r x) (Icc a b)) : Along K f v (Icc a b) := by
  have hj : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ univ) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' _ K
      (fun t ht => (hl t ht).lipschitzOnWith) (fun y _ => hc y)
  have hg : ContinuousOn (fun s => g s (v s)) (Icc a b) :=
    hj.comp (continuousOn_id.prodMk hv) (fun _ ht => ⟨ht,mem_univ _⟩)
  have ha : ∀ᵐ s ∂volume.restrict (Icc a b), s ∈ Ioo a b := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ⟨hg.integrableOn_Icc.congr ?_,?_,max ‖f a (v a)‖ (max ‖f b (v b)‖ M),?_⟩
  · filter_upwards [ha] with s hs using congrFun (he hs) (v s)
  · filter_upwards [ha] with s hs
    rw [← he hs]
    exact hl s (Ioo_subset_Icc_self hs)
  · intro s hs
    rcases hs.1.eq_or_lt with rfl|h
    · exact le_max_left _ _
    apply le_max_of_le_right
    rcases hs.2.eq_or_lt with rfl|h'
    · exact le_max_left _ _
    rw [← he (show s ∈ Ioo a b from ⟨h,h'⟩)]
    exact le_max_of_le_right (hM s hs)

private theorem along (hp : TrialPieces D K a b f) (hab : a ≤ b)
    (hv : ContinuousOn v (Icc a b)) : Along K f v (Icc a b) := by
  have aux (U : Finset ℝ) : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t →
      (∀ q ∈ D, q ∈ Ioo s t → q ∈ U) → Along K f v (Icc s t) := by
    induction U using Finset.induction_on with
    | empty =>
      intro s hs t ht hst hD
      obtain ⟨g,he,hl,hc⟩ := hp s hs t ht hst
        (fun q hq h => Finset.notMem_empty q (hD q hq h))
      exact along_step (hv.mono (Icc_subset_Icc hs.1 ht.2)) he hl hc
    | @insert m U _ ih =>
      intro s hs t ht hst hD
      by_cases hm : m ∈ Ioo s t
      · have hI : m ∈ Icc a b := ⟨hs.1.trans hm.1.le,hm.2.le.trans ht.2⟩
        have h₁ := ih s hs m hI hm.1 (fun q hq h =>
          (Finset.mem_insert.mp (hD q hq ⟨h.1,h.2.trans hm.2⟩)).resolve_left h.2.ne)
        have h₂ := ih m hI t ht hm.2 (fun q hq h =>
          (Finset.mem_insert.mp (hD q hq ⟨hm.1.trans h.1,h.2⟩)).resolve_left h.1.ne')
        rw [← Icc_union_Icc_eq_Icc hm.1.le hm.2.le]
        exact h₁.union h₂
      exact ih s hs t ht hst (fun q hq h =>
        (Finset.mem_insert.mp (hD q hq h)).resolve_left (fun he => hm (he ▸ h)))
  rcases hab.eq_or_lt with rfl|h
  · refine along_step (g := fun _ _ => 0) hv ?_ (fun _ _ => ?_) (fun _ => continuousOn_const)
    · exact fun s hs => False.elim (lt_irrefl _ (hs.1.trans hs.2))
    · exact (LipschitzWith.const (0 : E)).weaken zero_le
  exact aux D a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) h (fun _ hq _ => hq)

theorem integrableOn (hp : TrialPieces D K a b f) (hab : a ≤ b)
    (hv : ContinuousOn v (Icc a b)) : IntegrableOn (fun s => f s (v s)) (Icc a b) :=
  (along hp hab hv).1

theorem aestronglyMeasurable (hp : TrialPieces D K a b f) (hab : a ≤ b)
    (hv : ContinuousOn v (Icc a b)) :
    AEStronglyMeasurable (fun s => f s (v s)) (volume.restrict (Icc a b)) :=
  (hp.integrableOn hab hv).aestronglyMeasurable

theorem lipschitz_ae (hp : TrialPieces D K a b f) (hab : a ≤ b) :
    ∀ᵐ s ∂volume.restrict (Icc a b), LipschitzWith K (f s) :=
  (along hp hab (v := fun _ => 0) continuousOn_const).2.1

theorem bound (hp : TrialPieces D K a b f) (hab : a ≤ b) (hv : ContinuousOn v (Icc a b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc a b, ‖f s (v s)‖ ≤ M := by
  obtain ⟨M,hM⟩ := (along hp hab hv).2.2
  exact ⟨M,(norm_nonneg _).trans (hM a (left_mem_Icc.mpr hab)),hM⟩

theorem linear_growth (hp : TrialPieces D K a b f) (hab : a ≤ b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ s ∂volume.restrict (Icc a b), ∀ x, ‖f s x‖ ≤ M + K * ‖x‖ := by
  obtain ⟨M,hM,h₀⟩ := hp.bound hab (v := fun _ => 0) continuousOn_const
  refine ⟨M,hM,?_⟩
  filter_upwards [hp.lipschitz_ae hab,ae_restrict_mem measurableSet_Icc] with s hl hs x
  rw [add_comm M,← dist_zero_right (f s x)]
  refine (dist_triangle _ (f s 0) _).trans (add_le_add ?_ ?_)
  · simpa only [dist_zero_right] using hl.dist_le_mul x 0
  · rw [dist_zero_right]
    exact h₀ s hs

end Glass.TrialPieces
