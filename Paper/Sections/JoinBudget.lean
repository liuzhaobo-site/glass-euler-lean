import Paper.Sections.WaitBudget
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Abel

/-! Concatenate paths with matching strong traces. All statements about
the joining slice use almost everywhere equality of spatial profiles. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Glass

def joinPath (U V : Path) (T : ℝ) : Path :=
  fun t => if t ≤ T then U t else V (t-T)

variable {γ L T S ρ : ℝ} {p : State} {U V : Path} {f : Profile}

theorem join_initial (hT : 0 < T) (hi : SliceEq L (U 0) f) :
    SliceEq L (joinPath U V T 0) f := by
  simpa only [joinPath, ite_eq_left hT.le] using hi

theorem join_terminal (hS : 0 < S) (hf : SliceEq L (V S) f) :
    SliceEq L (joinPath U V T (T+S)) f := by
  rw [joinPath, ite_eq_right (not_le.mpr (lt_add_of_pos_right T hS)), add_sub_cancel_left]
  exact hf

private theorem left_clock (hT : 0 < T) :
    MapsTo (fun t => min t T) (Icc 0 (T+S)) (Icc 0 T) :=
  fun _ ht => ⟨le_min ht.1 hT.le, min_le_right _ _⟩

private theorem right_clock (hS : 0 < S) :
    MapsTo (fun t => max 0 (t-T)) (Icc 0 (T+S)) (Icc 0 S) :=
  fun t ht => ⟨le_max_left _ _, max_le hS.le (by linarith [ht.2])⟩

private theorem join_slices {P : Profile → Prop}
    (hu : ∀ t ∈ Icc 0 T, P (U t)) (hv : ∀ t ∈ Icc 0 S, P (V t)) :
    ∀ t ∈ Icc 0 (T+S), P (joinPath U V T t) := by
  intro t ht
  by_cases h : t ≤ T
  · rw [joinPath, ite_eq_left h]
    exact hu t ⟨ht.1,h⟩
  · rw [joinPath, ite_eq_right h]
    exact hv _ ⟨sub_nonneg.mpr (le_of_not_ge h), by linarith [ht.2]⟩

/-- A decomposition at fixed t. No common spatial null set for all t is required. -/
private theorem join_decomp (he : SliceEq L (U T) (V 0)) (t : ℝ) :
    ∀ᵐ x ∂dx L, joinPath U V T t x =
      U (min t T) x + V (max 0 (t-T)) x - V 0 x := by
  unfold SliceEq at he
  filter_upwards [he] with x hx
  by_cases ht : t ≤ T
  · rw [joinPath, ite_eq_left ht, min_eq_left ht, max_eq_left (sub_nonpos.mpr ht),
      add_sub_cancel_right]
  · have h := le_of_not_ge ht
    rw [joinPath, ite_eq_right ht, min_eq_right h, max_eq_right (sub_nonneg.mpr h), hx]
    abel

private theorem join_l1 (hu : ∀ t ∈ Icc 0 T, Integrable (U t) (dx L))
    (hv : ∀ t ∈ Icc 0 S, Integrable (V t) (dx L)) (hT : 0 < T) (hS : 0 < S)
    (he : SliceEq L (U T) (V 0)) {s t : ℝ} (hs : s ∈ Icc 0 (T+S)) (ht : t ∈ Icc 0 (T+S)) :
    l1 L (joinPath U V T t) (joinPath U V T s) ≤
      l1 L (U (min t T)) (U (min s T)) +
      l1 L (V (max 0 (t-T))) (V (max 0 (s-T))) := by
  have hi := join_slices (P := fun f => Integrable f (dx L)) hu hv
  have h₁ := ((hu _ (left_clock hT ht)).sub (hu _ (left_clock hT hs))).norm
  have h₂ := ((hv _ (right_clock hS ht)).sub (hv _ (right_clock hS hs))).norm
  simp only [Pi.sub_apply] at h₁ h₂
  unfold l1
  rw [← integral_add h₁ h₂]
  apply integral_mono_ae ((hi _ ht).sub (hi _ hs)).norm (h₁.add h₂)
  filter_upwards [join_decomp he t, join_decomp he s] with x hx hy
  simp only [Pi.sub_apply, Pi.add_apply, hx, hy]
  rw [show U (min t T) x + V (max 0 (t-T)) x - V 0 x -
      (U (min s T) x + V (max 0 (s-T)) x - V 0 x) =
      (U (min t T) x - U (min s T) x) +
        (V (max 0 (t-T)) x - V (max 0 (s-T)) x) by abel]
  exact norm_add_le _ _

theorem join_budget (hu : Budget L T p ρ U) (hv : Budget L S p ρ V)
    (hT : 0 < T) (hS : 0 < S) (he : SliceEq L (U T) (V 0)) :
    Budget L (T+S) p ρ (joinPath U V T) := by
  have hn := join_slices (P := Near L p ρ) hu.2 hv.2
  refine ⟨fun s hs => ⟨(hn s hs).1, ?_⟩, hn⟩
  have h₁ : ContinuousWithinAt (fun t => min t T) (Icc 0 (T+S)) s :=
    (continuous_id.min continuous_const).continuousWithinAt
  have h₂ : ContinuousWithinAt (fun t => max 0 (t-T)) (Icc 0 (T+S)) s :=
    (continuous_const.max (continuous_id.sub continuous_const)).continuousWithinAt
  have hl := (hu.1 _ (left_clock hT hs)).2.comp
    (h₁.tendsto_nhdsWithin (left_clock hT))
  have hr := (hv.1 _ (right_clock hS hs)).2.comp
    (h₂.tendsto_nhdsWithin (right_clock hS))
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
    (g := fun t => l1 L (U (min t T)) (U (min s T)) +
      l1 L (V (max 0 (t-T))) (V (max 0 (s-T))))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact join_l1 (fun t ht => (hu.1 t ht).1) (fun t ht => (hv.1 t ht).1) hT hS he hs ht
  · simpa only [add_zero, Function.comp_apply] using hl.add hr

theorem join_timeLip (hu : TimeLip L T U) (hv : TimeLip L S V)
    (hT : 0 < T) (hS : 0 < S) (he : SliceEq L (U T) (V 0)) :
    TimeLip L (T+S) (joinPath U V T) := by
  obtain ⟨K,hK,hu'⟩ := hu.2
  obtain ⟨J,hJ,hv'⟩ := hv.2
  refine ⟨join_slices (P := fun f => Integrable f (dx L)) hu.1 hv.1,
    K+J,add_nonneg hK hJ,?_⟩
  intro s hs t ht
  have h₁ : |min t T - min s T| ≤ |t-s| := by
    simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (t-s))] using
      abs_min_sub_min_le_max t T s T
  have h₂ : |max 0 (t-T) - max 0 (s-T)| ≤ |t-s| := by
    simpa only [sub_self,abs_zero,sub_sub_sub_cancel_right,max_eq_right (abs_nonneg (t-s))] using
      abs_max_sub_max_le_max (0:ℝ) (t-T) 0 (s-T)
  rw [add_mul]
  exact (join_l1 hu.1 hv.1 hT hS he hs ht).trans (add_le_add
    ((hu' _ (left_clock hT hs) _ (left_clock hT ht)).trans (mul_le_mul_of_nonneg_left h₁ hK))
    ((hv' _ (right_clock hS hs) _ (right_clock hS ht)).trans (mul_le_mul_of_nonneg_left h₂ hJ)))

theorem join_measurable (hu : Admissible γ L T U) (hv : Admissible γ L S V) :
    AEStronglyMeasurable (fun z : ℝ × ℝ => joinPath U V T z.1 z.2)
      (volume.restrict (strip L (T+S))) := by
  classical
  let s : Set (ℝ × ℝ) := {z | z.1 ≤ T}
  have hs : MeasurableSet s := measurableSet_le measurable_fst measurable_const
  have hold : AEStronglyMeasurable (fun z : ℝ × ℝ => U z.1 z.2)
      (volume.restrict (Ioc 0 T ×ˢ Ioo 0 L)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← restrict_Ioo_eq_restrict_Ioc,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hu.1
  have hi : AEStronglyMeasurable (fun z : ℝ × ℝ => U z.1 z.2)
      ((volume.restrict (strip L (T+S))).restrict s) := by
    rw [Measure.restrict_restrict hs]
    apply hold.mono_measure
    apply Measure.restrict_mono _ le_rfl
    intro z hz
    exact ⟨⟨hz.2.1.1, hz.1⟩, hz.2.2⟩
  have hpres : MeasurePreserving (Prod.map (fun t : ℝ => t-T) id)
      (volume : Measure (ℝ × ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_right volume (-T)).prod (MeasurePreserving.id volume)
  have hm : MapsTo (Prod.map (fun t : ℝ => t-T) id)
      (sᶜ ∩ strip L (T+S)) (strip L S) := by
    intro z hz
    have ht : ¬ z.1 ≤ T := hz.1
    exact ⟨⟨sub_pos.mpr (not_le.mp ht), by
      change z.1 - T < S
      linarith [hz.2.1.2]⟩, hz.2.2⟩
  have hj : AEStronglyMeasurable (fun z : ℝ × ℝ => V (z.1-T) z.2)
      ((volume.restrict (strip L (T+S))).restrict sᶜ) := by
    rw [Measure.restrict_restrict hs.compl]
    exact hv.1.comp_quasiMeasurePreserving (hpres.quasiMeasurePreserving.restrict hm)
  refine (AEStronglyMeasurable.piecewise hs.nullMeasurableSet hi hj).congr ?_
  apply Eventually.of_forall
  intro z
  change s.piecewise (fun z => U z.1 z.2) (fun z => V (z.1-T) z.2) z =
    joinPath U V T z.1 z.2
  by_cases hz : z.1 ≤ T
  · simp only [piecewise_eq_of_mem s _ _ (show z ∈ s from hz), joinPath, ite_eq_left hz]
  · simp only [piecewise_eq_of_notMem s _ _ (show z ∉ s from hz), joinPath, ite_eq_right hz]

theorem join_compact (hu : Admissible γ L T U) (hv : Admissible γ L S V) :
    ∃ K : Set State, IsCompact K ∧ K ⊆ {u | Physical γ u} ∧
      ∀ t ∈ Icc 0 (T+S), ∀ᵐ x ∂dx L, joinPath U V T t x ∈ K := by
  obtain ⟨K,hK,h₁,ha⟩ := hu.2.1
  obtain ⟨J,hJ,h₂,hb⟩ := hv.2.1
  refine ⟨K ∪ J, hK.union hJ, union_subset h₁ h₂,
    join_slices (P := fun f => ∀ᵐ x ∂dx L, f x ∈ K ∪ J) ?_ ?_⟩
  · exact fun t ht => (ha t ht).mono fun _ hx => Or.inl hx
  · exact fun t ht => (hb t ht).mono fun _ hx => Or.inr hx

end Glass
