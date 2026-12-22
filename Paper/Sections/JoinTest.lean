import Paper.Sections.WeakMoment

/-! Time translation of a test on the second piece of a concatenated path. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace Glass

variable {L T S : ℝ} {φ : Test} {E Q : State → ℝ} {V : Path}

def shiftTest (T : ℝ) (φ : Test) : Test := fun z => φ (z + (T,0))

def weakFn (U : Path) (E Q : State → ℝ) (φ : Test) (z : ℝ × ℝ) : ℝ :=
  E (U z.1 z.2) * fderiv ℝ φ z (1,0) + Q (U z.1 z.2) * fderiv ℝ φ z (0,1)

theorem shiftTest_smooth (T : ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (shiftTest T φ) :=
  hφ.comp (contDiff_id.add contDiff_const)

theorem shiftTest_compact (T : ℝ) (hφ : HasCompactSupport φ) :
    HasCompactSupport (shiftTest T φ) :=
  hφ.comp_homeomorph (Homeomorph.addRight ((T,0) : ℝ × ℝ))

theorem shiftTest_fderiv (T : ℝ) (φ : Test) (z : ℝ × ℝ) :
    fderiv ℝ (shiftTest T φ) z = fderiv ℝ φ (z + (T,0)) := by
  unfold shiftTest
  rw [fderiv_comp_add_right]

/-- No time-support requirement on the second slab: the original test
may be nonzero at the interface. -/
theorem shiftTest_valid (hφ : IsTest L (T+S) φ) :
    ContDiff ℝ ∞ (shiftTest T φ) ∧ HasCompactSupport (shiftTest T φ) ∧
      tsupport (shiftTest T φ) ⊆ univ ×ˢ Ioo 0 L := by
  refine ⟨shiftTest_smooth T hφ.1, shiftTest_compact T hφ.2.1, ?_⟩
  intro z hz
  have hh : z + (T,0) ∈ tsupport φ :=
    tsupport_comp_subset_preimage (f := fun w : ℝ × ℝ => w + (T,0)) φ
      (continuous_id.add continuous_const) hz
  refine ⟨mem_univ _, ?_⟩
  simpa only [Prod.snd_add, add_zero] using (hφ.2.2 hh).2

theorem timeShift_preserving (T : ℝ) :
    MeasurePreserving (fun z : ℝ × ℝ => z + (T,0)) volume volume := by
  have he : (fun z : ℝ × ℝ => z + (T,0)) =
      Prod.map (fun t : ℝ => t+T) (id : ℝ → ℝ) := by
    ext z <;> simp
  rw [he, Measure.volume_eq_prod]
  exact (measurePreserving_add_right volume T).prod (MeasurePreserving.id volume)

theorem timeShift_preimage (L T S : ℝ) :
    (fun z : ℝ × ℝ => z + (T,0)) ⁻¹' (Ioo T (T+S) ×ˢ Ioo 0 L) = strip L S := by
  ext z
  change (z.1+T ∈ Ioo T (T+S) ∧ z.2+0 ∈ Ioo 0 L) ↔
    (z.1 ∈ Ioo 0 S ∧ z.2 ∈ Ioo 0 L)
  rw [add_zero]
  exact and_congr (by simp only [mem_Ioo]; constructor <;> rintro ⟨ha,hb⟩ <;>
    constructor <;> linarith) Iff.rfl

theorem weakFn_shift (T : ℝ) (V : Path) (E Q : State → ℝ) (φ : Test) (z : ℝ × ℝ) :
    weakFn (fun t => V (t-T)) E Q φ (z + (T,0)) = weakFn V E Q (shiftTest T φ) z := by
  simp only [weakFn, shiftTest_fderiv, Prod.fst_add, Prod.snd_add, add_zero, add_sub_cancel_right]

/-- Change variables on the second open time slab, keeping the spatial domain fixed. -/
theorem weak_shift (hi : IntegrableOn (weakFn V E Q (shiftTest T φ)) (strip L S)) :
    IntegrableOn (weakFn (fun t => V (t-T)) E Q φ) (Ioo T (T+S) ×ˢ Ioo 0 L) ∧
    (∫ z in Ioo T (T+S) ×ˢ Ioo 0 L, weakFn (fun t => V (t-T)) E Q φ z) =
      weak L S V E Q (shiftTest T φ) := by
  have hp := timeShift_preserving T
  have he : MeasurableEmbedding (fun z : ℝ × ℝ => z + (T,0)) :=
    (Homeomorph.addRight ((T,0) : ℝ × ℝ)).isClosedEmbedding.measurableEmbedding
  constructor
  · rw [← hp.integrableOn_comp_preimage he, timeShift_preimage]
    simpa only [Function.comp_def, weakFn_shift] using hi
  · rw [← hp.setIntegral_preimage_emb he, timeShift_preimage]
    simp only [weakFn_shift]
    rfl

end Glass
