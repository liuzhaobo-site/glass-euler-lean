import Paper.Defs.Euler
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-! Constant waiting after arrival. The trace at the joining time is kept
literally, even when it agrees with the target only almost everywhere. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Glass

def waitPath (U : Path) (T : ℝ) (q : State) : Path :=
  fun t => if t ≤ T then U t else const q

variable {γ L T R ρ : ℝ} {p q : State} {U : Path} {f g : Profile}

theorem wait_initial (hT : 0 < T) (hi : SliceEq L (U 0) f) :
    SliceEq L (waitPath U T q 0) f := by
  simpa only [waitPath, ite_eq_left hT.le] using hi

theorem wait_terminal (he : SliceEq L (U T) (const q)) (htt : T ≤ R) :
    SliceEq L (waitPath U T q R) (const q) := by
  rcases htt.eq_or_lt with rfl | ht
  · simpa only [waitPath, ite_eq_left le_rfl] using he
  · rw [waitPath, ite_eq_right (not_le.mpr ht)]
    exact EventuallyEq.rfl

/-- The set of representatives in the definition of essential variation
depends only on the almost everywhere equivalence class. -/
theorem tv_slice_eq (he : SliceEq L f g) : tv L f = tv L g := by
  have heq : SliceEq L f = SliceEq L g := by
    funext k
    apply propext
    unfold SliceEq at he ⊢
    exact ⟨fun hk => he.symm.trans hk, fun hk => he.trans hk⟩
  unfold tv
  rw [heq]

theorem near_slice_eq (hf : Near L p ρ f) (he : SliceEq L f g) : Near L p ρ g := by
  have ha : (fun x => f x - p) =ᵐ[dx L] (fun x => g x - p) := by
    unfold SliceEq at he
    filter_upwards [he] with x hx using congrArg (· - p) hx
  refine ⟨hf.1.congr he, ?_⟩
  rw [← tv_slice_eq he, ← eLpNorm_congr_ae ha]
  exact hf.2

theorem wait_slice (he : SliceEq L (U T) (const q)) (t : ℝ) :
    SliceEq L (U (min t T)) (waitPath U T q t) := by
  by_cases ht : t ≤ T
  · rw [waitPath, ite_eq_left ht, min_eq_left ht]
    exact EventuallyEq.rfl
  · rw [waitPath, ite_eq_right ht, min_eq_right (le_of_not_ge ht)]
    exact he

theorem wait_budget (hb : Budget L T p ρ U) (he : SliceEq L (U T) (const q))
    (hT : 0 < T) (_htt : T ≤ R) : Budget L R p ρ (waitPath U T q) := by
  have hm : MapsTo (fun t => min t T) (Icc 0 R) (Icc 0 T) :=
    fun t ht => ⟨le_min ht.1 hT.le, min_le_right _ _⟩
  have hn (t : ℝ) (ht : t ∈ Icc 0 R) : Near L p ρ (waitPath U T q t) :=
    near_slice_eq (hb.2 _ (hm ht)) (wait_slice he t)
  refine ⟨fun s hs => ⟨(hn s hs).1, ?_⟩, hn⟩
  have hc : ContinuousWithinAt (fun t => min t T) (Icc 0 R) s :=
    (continuous_id.min continuous_const).continuousWithinAt
  refine ((hb.1 _ (hm hs)).2.comp (hc.tendsto_nhdsWithin hm)).congr' ?_
  filter_upwards with t
  change l1 L (U (min t T)) (U (min s T)) =
    l1 L (waitPath U T q t) (waitPath U T q s)
  have ht := wait_slice he t
  have hs' := wait_slice he s
  unfold SliceEq at ht hs'
  apply integral_congr_ae
  filter_upwards [ht, hs'] with x htx hsx
  rw [htx, hsx]

/-- Include the interface in the old strip. Its time section is a singleton
of zero Lebesgue measure. -/
theorem wait_measurable (hu : Admissible γ L T U) (R : ℝ) (q : State) :
    AEStronglyMeasurable (fun z : ℝ × ℝ => waitPath U T q z.1 z.2)
      (volume.restrict (strip L R)) := by
  classical
  let s : Set (ℝ × ℝ) := {z | z.1 ≤ T}
  have hs : MeasurableSet s := measurableSet_le measurable_fst measurable_const
  have hold : AEStronglyMeasurable (fun z : ℝ × ℝ => U z.1 z.2)
      (volume.restrict (Ioc 0 T ×ˢ Ioo 0 L)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← restrict_Ioo_eq_restrict_Ioc,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hu.1
  have hi : AEStronglyMeasurable (fun z : ℝ × ℝ => U z.1 z.2)
      ((volume.restrict (strip L R)).restrict s) := by
    rw [Measure.restrict_restrict hs]
    apply hold.mono_measure
    apply Measure.restrict_mono _ le_rfl
    intro z hz
    exact ⟨⟨hz.2.1.1, hz.1⟩, hz.2.2⟩
  have hj : AEStronglyMeasurable (fun _ : ℝ × ℝ => q)
      ((volume.restrict (strip L R)).restrict sᶜ) := aestronglyMeasurable_const
  refine (AEStronglyMeasurable.piecewise hs.nullMeasurableSet hi hj).congr ?_
  apply Eventually.of_forall
  intro z
  change (s.piecewise (fun z => U z.1 z.2) (fun _ => q) z) = waitPath U T q z.1 z.2
  by_cases hz : z.1 ≤ T
  · simp only [piecewise_eq_of_mem s _ _ (show z ∈ s from hz), waitPath, ite_eq_left hz]
  · simp only [piecewise_eq_of_notMem s _ _ (show z ∉ s from hz), waitPath, ite_eq_right hz, const]

theorem wait_compact (hu : Admissible γ L T U) (hq : Physical γ q) (R : ℝ) :
    ∃ K : Set State, IsCompact K ∧ K ⊆ {u | Physical γ u} ∧
      ∀ t ∈ Icc 0 R, ∀ᵐ x ∂dx L, waitPath U T q t x ∈ K := by
  obtain ⟨K, hK, hs, hv⟩ := hu.2.1
  refine ⟨insert q K, hK.insert q, insert_subset hq hs, ?_⟩
  intro t ht
  by_cases h : t ≤ T
  · rw [waitPath, ite_eq_left h]
    exact (hv t ⟨ht.1, h⟩).mono fun _ hx => mem_insert_of_mem _ hx
  · rw [waitPath, ite_eq_right h]
    exact Eventually.of_forall fun _ => mem_insert _ _

end Glass
