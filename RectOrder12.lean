import Crop12
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.Layercake

/-! A comparison on open rectangles of the plane extends to every
Borel set by the Besicovitch covering theorem. The radii are selected
to avoid mass on the boundaries, so no multiplicity factor occurs. -/
noncomputable section
open Set Metric MeasureTheory Filter Glass.New12
open scoped ENNReal
namespace Glass.EntropyLocal12
variable {L T : ℝ} {μ ν : Measure (ℝ × ℝ)}

private theorem good_radii (μ : Measure (ℝ × ℝ)) (x : ℝ × ℝ) :
    ∀ᵐ r : ℝ, μ (closedBall x r) = μ (ball x r) := by
  have hc : {r : ℝ | μ (closedBall x r) ≠ μ (ball x r)}.Countable :=
    countable_meas_le_ne_meas_lt μ (fun z => OrderDual.toDual (dist z x))
  exact hc.measure_zero volume

private theorem good_ball (μ : Measure (ℝ × ℝ)) {s : Set (ℝ × ℝ)}
    (hs : IsOpen s) {x : ℝ × ℝ} (hx : x ∈ s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ Ioo 0 δ, closedBall x r ⊆ s ∧ μ (closedBall x r) = μ (ball x r) := by
  obtain ⟨R,hR,hxR⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  have he : (volume.restrict (Ioo (0:ℝ) (min R δ))) ≠ 0 := by
    rw [Ne,Measure.restrict_eq_zero,Real.volume_Ioo,sub_zero]
    exact (ENNReal.ofReal_pos.mpr (lt_min hR hδ)).ne'
  have : NeZero (volume.restrict (Ioo (0:ℝ) (min R δ))) := ⟨he⟩
  obtain ⟨r,hr,he'⟩ := ((ae_restrict_mem (μ := volume)
    (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) (min R δ)))).and
      (ae_restrict_of_ae (good_radii μ x))).exists
  exact ⟨r,⟨hr.1,(lt_min_iff.mp hr.2).2⟩,
    (closedBall_subset_ball (lt_min_iff.mp hr.2).1).trans hxR,he'⟩

theorem ball_order [SFinite ν] [ν.OuterRegular] {s : Set (ℝ × ℝ)}
    (hs : IsOpen s) (h : ∀ x ∈ s, ∀ r > 0, closedBall x r ⊆ s →
      μ (ball x r) ≤ ν (ball x r)) :
    ∀ A ⊆ s, μ A ≤ ν A := by
  intro A hA
  let f := fun x => {r : ℝ | closedBall x r ⊆ s ∧ μ (closedBall x r) = μ (ball x r)}
  have hf : ∀ x ∈ A, ∀ δ > 0, (f x ∩ Ioo 0 δ).Nonempty := by
    intro x hx δ hδ
    obtain ⟨r,hr,hr'⟩ := good_ball μ hs (hA hx) hδ
    exact ⟨r,hr',hr⟩
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let g := fun x => f x ∩ Ioi 0
  have hg : ∀ x ∈ A, ∀ δ > 0, (g x ∩ Ioo 0 δ).Nonempty := by
    intro x hx δ hδ
    obtain ⟨r,hr,hr'⟩ := hf x hx δ hδ
    exact ⟨r,⟨hr,hr'.1⟩,hr'⟩
  obtain ⟨t,r,hc,ht,hr,hcover,hsum⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le ν (ENNReal.coe_pos.mpr hε).ne' g A hg
  refine (measure_mono hcover).trans ((measure_biUnion_le μ hc _).trans
    ((ENNReal.tsum_le_tsum ?_).trans hsum))
  intro x
  obtain ⟨⟨hsub,he⟩,hx⟩ := hr x x.property
  exact he.trans_le ((h _ (hA (ht x.property)) _ hx hsub).trans (measure_mono ball_subset_closedBall))

theorem rectangle_order [SFinite ν] [ν.OuterRegular]
    (h : ∀ a b S R : ℝ, 0 ≤ a → 0 ≤ b → a+S ≤ T → b+R ≤ L → 0 < S → 0 < R →
      μ (cropRect a b S R) ≤ ν (cropRect a b S R)) :
    ∀ A ⊆ strip L T, μ A ≤ ν A := by
  refine ball_order (isOpen_Ioo.prod isOpen_Ioo) ?_
  rintro ⟨a,b⟩ _ r hr hsub
  rw [← closedBall_prod_same,Real.closedBall_eq_Icc,Real.closedBall_eq_Icc] at hsub
  have hm := hsub (show (a-r,b-r) ∈ Icc (a-r) (a+r) ×ˢ Icc (b-r) (b+r) from
    ⟨left_mem_Icc.mpr (by linarith),left_mem_Icc.mpr (by linarith)⟩)
  have hp := hsub (show (a+r,b+r) ∈ Icc (a-r) (a+r) ×ˢ Icc (b-r) (b+r) from
    ⟨right_mem_Icc.mpr (by linarith),right_mem_Icc.mpr (by linarith)⟩)
  have he : ball (a,b) r = cropRect (a-r) (b-r) (2*r) (2*r) := by
    rw [← ball_prod_same,Real.ball_eq_Ioo,Real.ball_eq_Ioo,cropRect,
      show a-r+2*r = a+r by ring,show b-r+2*r = b+r by ring]
  rw [he]
  exact h _ _ _ _ hm.1.1.le hm.2.1.le
    (by rw [show a-r+2*r = a+r by ring]; exact hp.1.2.le)
    (by rw [show b-r+2*r = b+r by ring]; exact hp.2.2.le)
    (by positivity) (by positivity)

end Glass.EntropyLocal12
