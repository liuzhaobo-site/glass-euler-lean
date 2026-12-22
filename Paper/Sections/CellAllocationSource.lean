import Paper.Sections.BookCellCrossing
import Paper.Sections.AllocationTrial

/-! §9.2. Isolate one actual a,d coefficient on its designated overlap.
The stationary drift is separate from the new source. -/
open Set MeasureTheory Filter
namespace Glass

variable {γ h A H w c B : ℝ} {φ : ℝ → ℝ}
    {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {a : TrialBand ι .a H} {d : TrialBand κ .d H}
    {k : TrialBand ν .k H} {P : ℝ → ℝ → CrossingBook ι κ ν}

omit [Fintype ν] in
theorem CrossingBook.yad_le_source {p : CrossingBook ι κ ν}
    (hy : ∀ l i, 0 ≤ p.yad l i) {r : ν} (he : p.dest = r) (l : ι) (i : κ) :
    p.yad l i ≤ p.source r := by
  simp only [CrossingBook.source,he,↓reduceIte]
  exact (Finset.single_le_sum (fun j _ => hy l j) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (fun m _ => Finset.sum_nonneg fun j _ => hy m j)
      (Finset.mem_univ l))

/-- A single measured coefficient suffices. Its integrability on the
open overlap follows by domination by the actual stationary source. -/
theorem BookTrial.cell_allocation_of_measurable (ht : BookTrial a d k P h B)
    (hh : 0 < h) (hB : 0 ≤ B) (hw : StationaryMeasurable P H)
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i, 0 ≤ (P t x).yad l i)
    (l : ι) (i : κ) (r : ν)
    (hm : ∀ᵐ t ∂volume.restrict (Icc 0 H),
      AEStronglyMeasurable (fun x => (P t x).yad l i) volume)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, |x-c| < w/2 →
      leafShape φ (w^5) (x-a.X l t) * leafShape φ (w^5) (x-d.X i t) ≠ 0 →
      (P t x).dest = r ∧ DesignatedRow γ h A (a.m l t) (d.m i t)
        (leafShape φ (w^5) (x-a.X l t)) (leafShape φ (w^5) (x-d.X i t)) ((P t x).yad l i)) :
    CellAllocation γ h A H w c φ (a.X l) (d.X i) (a.m l) (d.m i) (stationaryBirth P r) := by
  have hi := (ht.drift_split hh hB r (hw r)).2.prod_right_ae
  filter_upwards [hi,hy,hm,hr] with t ht' hy' hm' hr'
  -- Clipping by the total source does not change the coefficient on the
  -- designated overlap, even when a density or both coefficients vanish.
  let F := fun x => min ((P t x).yad l i) ((P t x).source r)
  have hb : ∀ᵐ x, 0 ≤ F x ∧ F x ≤ (P t x).source r := by
    filter_upwards [hy'] with x hx
    exact ⟨le_min (hx l i) ((P t x).source_pos hx r),min_le_right _ _⟩
  have hf : Integrable F := ht'.mono'
    (hm'.aemeasurable.min ht'.aemeasurable).aestronglyMeasurable (by
    filter_upwards [hb] with x hx
    exact (Real.norm_of_nonneg hx.1).trans_le hx.2)
  refine ⟨F,hf,integral_mono_ae hf ht' (hb.mono fun _ hx => hx.2),?_⟩
  filter_upwards [hr',hb,hy'] with x he hx hp
  refine ⟨hx.1,fun hs hn => ?_⟩
  rw [show F x = (P t x).yad l i from min_eq_left
    (CrossingBook.yad_le_source hp (he hs hn).1 l i)]
  exact (he hs hn).2

/-- In the trial equations the standard measurable row data supply
both the stationary drift and the individual designated coefficient. -/
theorem BookTrial.cell_allocation (ht : BookTrial a d k P h B)
    (hh : 0 < h) (hB : 0 ≤ B) (hw : MeasurableRows P)
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i, 0 ≤ (P t x).yad l i)
    (l : ι) (i : κ) (r : ν)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, |x-c| < w/2 →
      leafShape φ (w^5) (x-a.X l t) * leafShape φ (w^5) (x-d.X i t) ≠ 0 →
      (P t x).dest = r ∧ DesignatedRow γ h A (a.m l t) (d.m i t)
        (leafShape φ (w^5) (x-a.X l t)) (leafShape φ (w^5) (x-d.X i t)) ((P t x).yad l i)) :
    CellAllocation γ h A H w c φ (a.X l) (d.X i) (a.m l) (d.m i) (stationaryBirth P r) := by
  refine ht.cell_allocation_of_measurable hh hB (hw.data a d k ht.ba ht.bd ht.bk).2 hy l i r ?_ hr
  exact Eventually.of_forall fun t =>
    ((hw.yad l i).comp (measurable_const (a := t) |>.prodMk measurable_id)).aestronglyMeasurable

end Glass
