import Paper.Sections.SpatialTest
import Mathlib.MeasureTheory.Measure.Content

/-! Open-set masses of order-zero distributions. The supremum only
uses smooth unit tests compactly supported in the intersection of
the observation set with the original strip. -/
noncomputable section
open Set MeasureTheory Function TopologicalSpace
open scoped ENNReal
namespace Glass.EntropyLocal12

abbrev Plane := ℝ × ℝ

def UnitTest (L T : ℝ) (s : Set Plane) (φ : Test) : Prop :=
  IsTest L T φ ∧ tsupport φ ⊆ s ∧ ∀ z, |φ z| ≤ 1

def mass (L T : ℝ) (F : Test → ℝ) (s : Set Plane) : ℝ≥0∞ :=
  ⨆ φ : {φ : Test // UnitTest L T s φ}, ENNReal.ofReal (F φ.val)

def TestAdd (L T : ℝ) (F : Test → ℝ) : Prop :=
  ∀ φ ψ, IsTest L T φ → IsTest L T ψ → F (φ + ψ) = F φ + F ψ

variable {L T : ℝ} {F : Test → ℝ} {φ ψ : Test} {s t : Set Plane}

theorem unit_zero (L T : ℝ) (s : Set Plane) : UnitTest L T s 0 := by
  exact ⟨⟨contDiff_zero_fun,HasCompactSupport.zero,by simp⟩,by simp,fun _ => by simp⟩

theorem mass_test (F : Test → ℝ) (h : UnitTest L T s φ) :
    ENNReal.ofReal (F φ) ≤ mass L T F s :=
  le_iSup (fun g : {g : Test // UnitTest L T s g} => ENNReal.ofReal (F g.val)) ⟨φ,h⟩

theorem mass_mono (h : s ⊆ t) : mass L T F s ≤ mass L T F t := by
  refine iSup_le ?_
  rintro ⟨φ,hp,hs,hb⟩
  exact mass_test F ⟨hp,hs.trans h,hb⟩

private theorem test_split (hs : IsOpen s) (ht : IsOpen t) (hp : UnitTest L T (s ∪ t) φ) :
    ∃ g k, UnitTest L T s g ∧ UnitTest L T t k ∧ φ = g+k := by
  have he : tsupport φ \ t ⊆ s := fun _ h => (hp.2.1 h.1).resolve_right h.2
  obtain ⟨V,hV,hv,hv'⟩ := normal_exists_closure_subset ((isClosed_tsupport φ).sdiff ht) hs he
  obtain ⟨W,hW,hw,hw'⟩ := normal_exists_closure_subset isClosed_closure hs hv'
  obtain ⟨θ,hd,hr,hsup,hθ⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    hW isClosed_closure hw
  let g : Test := fun z => θ z * φ z
  let k : Test := fun z => (1-θ z)*φ z
  have hg : tsupport g ⊆ tsupport φ := tsupport_mul_subset_right
  have hk : tsupport k ⊆ tsupport φ := tsupport_mul_subset_right
  have hgt : tsupport g ⊆ s := tsupport_mul_subset_left.trans
    (show tsupport θ ⊆ s by rw [tsupport,hsup]; exact hw')
  have hkt : tsupport k ⊆ t := by
    have h₀ : tsupport k ⊆ Vᶜ := by
      refine closure_minimal ?_ hV.isClosed_compl
      intro z hz h
      exact hz (by simp only [k,(hθ z).mp (subset_closure h),sub_self,zero_mul])
    intro z hz
    exact Classical.byContradiction fun h => h₀ hz (hv ⟨hk hz,h⟩)
  refine ⟨g,k,⟨⟨hd.mul hp.1.1,hp.1.2.1.of_isClosed_subset (isClosed_tsupport _) hg,
    hg.trans hp.1.2.2⟩,hgt,?_⟩,
    ⟨⟨(contDiff_const.sub hd).mul hp.1.1,
      hp.1.2.1.of_isClosed_subset (isClosed_tsupport _) hk,hk.trans hp.1.2.2⟩,hkt,?_⟩,?_⟩
  · intro z
    obtain ⟨h,h'⟩ := hr (mem_range_self z)
    rw [show g z = θ z * φ z from rfl,abs_mul,abs_of_nonneg h]
    exact (mul_le_of_le_one_left (abs_nonneg _) h').trans (hp.2.2 z)
  · intro z
    obtain ⟨h,h'⟩ := hr (mem_range_self z)
    rw [show k z = (1-θ z) * φ z from rfl,abs_mul,abs_of_nonneg (sub_nonneg.mpr h')]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ h)).trans (hp.2.2 z)
  · ext z
    simp only [g,k,Pi.add_apply]
    ring

theorem mass_union_le (ha : TestAdd L T F) (hs : IsOpen s) (ht : IsOpen t) :
    mass L T F (s ∪ t) ≤ mass L T F s + mass L T F t := by
  refine iSup_le ?_
  rintro ⟨φ,hφ⟩
  obtain ⟨g,k,hg,hk,rfl⟩ := test_split hs ht hφ
  change ENNReal.ofReal (F (g+k)) ≤ _
  rw [ha g k hg.1 hk.1]
  exact ENNReal.ofReal_add_le.trans (add_le_add (mass_test _ hg) (mass_test _ hk))

theorem mass_le_union (ha : TestAdd L T F) (hd : Disjoint s t) :
    mass L T F s + mass L T F t ≤ mass L T F (s ∪ t) := by
  have : Nonempty {φ : Test // UnitTest L T s φ} := ⟨⟨0,unit_zero _ _ _⟩⟩
  have : Nonempty {φ : Test // UnitTest L T t φ} := ⟨⟨0,unit_zero _ _ _⟩⟩
  unfold mass
  rw [ENNReal.iSup_add]
  refine iSup_le ?_
  rintro ⟨φ,hp⟩
  rw [ENNReal.add_iSup]
  refine iSup_le ?_
  rintro ⟨ψ,hq⟩
  change ENNReal.ofReal (F φ) + ENNReal.ofReal (F ψ) ≤ mass L T F _
  rcases le_total (F φ) 0 with h|h
  · rw [ENNReal.ofReal_of_nonpos h,zero_add]
    exact (mass_test _ hq).trans (mass_mono subset_union_right)
  rcases le_total (F ψ) 0 with k|k
  · rw [ENNReal.ofReal_of_nonpos k,add_zero]
    exact (mass_test _ hp).trans (mass_mono subset_union_left)
  rw [← ENNReal.ofReal_add h k,← ha φ ψ hp.1 hq.1]
  have hu : tsupport (φ+ψ) ⊆ tsupport φ ∪ tsupport ψ := tsupport_add φ ψ
  refine mass_test _ ⟨⟨hp.1.1.add hq.1.1,hp.1.2.1.add hq.1.2.1,
    hu.trans (union_subset hp.1.2.2 hq.1.2.2)⟩,
    hu.trans (union_subset_union hp.2.1 hq.2.1),?_⟩
  intro z
  rw [Pi.add_apply]
  by_cases hz : z ∈ s
  · rw [image_eq_zero_of_notMem_tsupport (mt (@hq.2.1 z) (disjoint_left.mp hd hz)),add_zero]
    exact hp.2.2 z
  rw [image_eq_zero_of_notMem_tsupport (mt (@hp.2.1 z) hz),zero_add]
  exact hq.2.2 z

end Glass.EntropyLocal12
