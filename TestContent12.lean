import TestMass12

/-! Extend the variation defined by compactly supported smooth tests
to a finite regular Borel measure. On open sets the extension agrees
exactly with the original supremum. -/
noncomputable section
open Set MeasureTheory TopologicalSpace
open scoped ENNReal
namespace Glass.EntropyLocal12

variable {L T : ℝ} {F : Test → ℝ} {s t : Set Plane}

def outerMass (L T : ℝ) (F : Test → ℝ) (s : Set Plane) : ℝ≥0∞ :=
  ⨅ u : {u : Set Plane // IsOpen u ∧ s ⊆ u}, mass L T F u.val

theorem outer_le_mass (hs : IsOpen t) (h : s ⊆ t) :
    outerMass L T F s ≤ mass L T F t :=
  iInf_le (fun u : {u : Set Plane // IsOpen u ∧ s ⊆ u} => mass L T F u.val) ⟨t,hs,h⟩

theorem outer_mono (h : s ⊆ t) : outerMass L T F s ≤ outerMass L T F t :=
  le_iInf fun u => outer_le_mass u.property.1 (h.trans u.property.2)

theorem outer_le_union (ha : TestAdd L T F) :
    outerMass L T F (s ∪ t) ≤ outerMass L T F s + outerMass L T F t := by
  unfold outerMass
  rw [ENNReal.iInf_add]
  refine le_iInf ?_
  rintro ⟨u,hu,hs⟩
  rw [ENNReal.add_iInf]
  refine le_iInf ?_
  rintro ⟨v,hv,ht⟩
  exact (outer_le_mass (hu.union hv) (union_subset_union hs ht)).trans (mass_union_le ha hu hv)

theorem outer_union (ha : TestAdd L T F) (hs : IsClosed s) (ht : IsClosed t)
    (hd : Disjoint s t) :
    outerMass L T F (s ∪ t) = outerMass L T F s + outerMass L T F t := by
  refine (outer_le_union ha).antisymm (le_iInf ?_)
  rintro ⟨w,hw,h⟩
  obtain ⟨u,v,hu,hv,hsu,htv,hd'⟩ := normal_separation hs ht hd
  have h₁ := outer_le_mass (L := L) (T := T) (F := F)
    (hu.inter hw) (subset_inter hsu (subset_union_left.trans h))
  have h₂ := outer_le_mass (L := L) (T := T) (F := F)
    (hv.inter hw) (subset_inter htv (subset_union_right.trans h))
  exact (add_le_add h₁ h₂).trans
    ((mass_le_union ha (hd'.mono inter_subset_left inter_subset_left)).trans
      (mass_mono (union_subset inter_subset_right inter_subset_right)))

theorem outer_finite (hf : mass L T F univ ≠ ∞) (s : Set Plane) :
    outerMass L T F s ≠ ∞ :=
  ne_top_of_le_ne_top hf (outer_le_mass isOpen_univ (subset_univ _))

def testContent (ha : TestAdd L T F) (hf : mass L T F univ ≠ ∞) : Content Plane where
  toFun k := (outerMass L T F (k : Set Plane)).toNNReal
  mono' k m h := ENNReal.toNNReal_mono (outer_finite hf _) (outer_mono h)
  sup_disjoint' k m h hk hm := by
    rw [Compacts.coe_sup,outer_union ha hk hm h,
      ENNReal.toNNReal_add (outer_finite hf _) (outer_finite hf _)]
  sup_le' k m := by
    rw [Compacts.coe_sup,← ENNReal.toNNReal_add (outer_finite hf _) (outer_finite hf _)]
    exact ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨outer_finite hf _,outer_finite hf _⟩)
      (outer_le_union ha)

theorem testContent_apply (ha : TestAdd L T F) (hf : mass L T F univ ≠ ∞)
    (k : Compacts Plane) : testContent ha hf k = outerMass L T F k :=
  ENNReal.coe_toNNReal (outer_finite hf _)

theorem testContent_open (ha : TestAdd L T F) (hf : mass L T F univ ≠ ∞)
    (hs : IsOpen s) : (testContent ha hf).measure s = mass L T F s := by
  rw [Content.measure_apply _ hs.measurableSet,Content.outerMeasure_of_isOpen _ s hs]
  refine le_antisymm (iSup₂_le ?_) (iSup_le ?_)
  · intro k hk
    rw [testContent_apply]
    exact outer_le_mass hs hk
  rintro ⟨φ,hp,hsub,hb⟩
  let k : Compacts Plane := ⟨tsupport φ,hp.2.1⟩
  refine le_trans ?_ ((testContent ha hf).le_innerContent k ⟨s,hs⟩ hsub)
  rw [testContent_apply]
  exact le_iInf fun u => mass_test F ⟨hp,u.property.2,hb⟩

theorem testContent_finite (ha : TestAdd L T F) (hf : mass L T F univ ≠ ∞) :
    IsFiniteMeasure (testContent ha hf).measure := by
  rw [isFiniteMeasure_iff,testContent_open ha hf isOpen_univ]
  exact lt_top_iff_ne_top.mpr hf

end Glass.EntropyLocal12
