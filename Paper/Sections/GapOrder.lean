import Paper.Sections.GroupGeometry
import Mathlib.Data.Finset.Powerset

/-! §§7.2 and 9.1. A formula for the maximum intervening gap that depends on
the labelled positions, with no choice of a permutation at tied positions. -/
noncomputable section
open Finset
open scoped Classical
namespace Glass

variable {ι : Type*} [Fintype ι] {N : ℕ}

private def separatingCuts (i j : ι) : Finset (Finset ι) :=
  (univ : Finset ι).powerset.filter (fun A => i ∈ A ∧ j ∉ A)

private def crossPairs (A : Finset ι) : Finset (ι × ι) :=
  univ.filter (fun z => z.1 ∈ A ∧ z.2 ∉ A)

private theorem cuts_nonempty {i j : ι} (h : i ≠ j) : (separatingCuts i j).Nonempty := by
  refine ⟨{i}, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), mem_singleton_self _, ?_⟩⟩
  exact fun he => h (mem_singleton.mp he).symm

private theorem cross_nonempty {i j : ι} {A : Finset ι} (hi : i ∈ A) (hj : j ∉ A) :
    (crossPairs A).Nonempty :=
  ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hi,hj⟩⟩

private def acrossGap (Y : ι → ℝ) (A : Finset ι) : ℝ :=
  if h : (crossPairs A).Nonempty then
    (crossPairs A).inf' h (fun z => |Y z.1 - Y z.2|) else 0

def orderFreeGap (Y : ι → ℝ) (i j : ι) : ℝ :=
  if h : i = j then 0 else (separatingCuts i j).sup' (cuts_nonempty h) (acrossGap Y)

@[simp] theorem orderFreeGap_diag (Y : ι → ℝ) (i : ι) : orderFreeGap Y i i = 0 := by
  simp [orderFreeGap]

theorem orderFreeGap_continuous (i j : ι) : Continuous (fun Y : ι → ℝ => orderFreeGap Y i j) := by
  by_cases h : i = j
  · subst j
    simp only [orderFreeGap_diag]
    exact continuous_const
  simp only [orderFreeGap, dite_eq_right h]
  apply Continuous.finset_sup'_apply (f := fun A (Y : ι → ℝ) => acrossGap Y A)
  intro A hA
  obtain ⟨hi,hj⟩ := (mem_filter.mp hA).2
  simp only [acrossGap,dite_eq_left (cross_nonempty hi hj)]
  apply Continuous.finset_inf'_apply (f := fun z : ι × ι => fun Y : ι → ℝ => |Y z.1 - Y z.2|)
  intro z _
  have hc (k : ι) : Continuous (fun Y : ι → ℝ => Y k) := continuous_apply k
  exact ((hc z.1).sub (hc z.2)).abs

theorem orderFreeGap_lt_iff (Y : ι → ℝ) {i j : ι} (h : i ≠ j) (r : ℝ) :
    orderFreeGap Y i j < r ↔
      ∀ A : Finset ι, i ∈ A → j ∉ A → ∃ a ∈ A, ∃ b ∉ A, |Y a - Y b| < r := by
  rw [orderFreeGap, dite_eq_right h, Finset.sup'_lt_iff]
  constructor
  · intro ht A hi hj
    have ha := ht A (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hi,hj⟩)
    rw [acrossGap,dite_eq_left (cross_nonempty hi hj),Finset.inf'_lt_iff] at ha
    obtain ⟨z,hz,hd⟩ := ha
    exact ⟨z.1,(mem_filter.mp hz).2.1,z.2,(mem_filter.mp hz).2.2,hd⟩
  · intro ht A hA
    obtain ⟨hi,hj⟩ := (mem_filter.mp hA).2
    obtain ⟨a,ha,b,hb,hd⟩ := ht A hi hj
    rw [acrossGap,dite_eq_left (cross_nonempty hi hj),Finset.inf'_lt_iff]
    exact ⟨(a,b),mem_filter.mpr ⟨mem_univ _,ha,hb⟩,hd⟩

theorem orderFreeGap_symm (Y : ι → ℝ) (i j : ι) :
    orderFreeGap Y i j = orderFreeGap Y j i := by
  by_cases h : i = j
  · rw [h]
  apply eq_of_forall_gt_iff
  intro r
  rw [orderFreeGap_lt_iff Y h,orderFreeGap_lt_iff Y (Ne.symm h)]
  have flip (i j : ι)
      (ht : ∀ A : Finset ι, i ∈ A → j ∉ A → ∃ a ∈ A, ∃ b ∉ A, |Y a - Y b| < r)
      (A : Finset ι) (hj : j ∈ A) (hi : i ∉ A) : ∃ a ∈ A, ∃ b ∉ A, |Y a - Y b| < r := by
    obtain ⟨a,ha,b,hb,hd⟩ := ht (univ \ A) (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
      (fun hj' => (mem_sdiff.mp hj').2 hj)
    have hba : b ∈ A := by
      by_contra hn
      exact hb (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
    exact ⟨b,hba,a,(mem_sdiff.mp ha).2,(abs_sub_comm _ _).trans_lt hd⟩
  exact ⟨flip i j,flip j i⟩

/-- Read the adjacent-gap test of §7 at width 1 and time 1-r. This
specialization realizes an arbitrary real threshold r. -/
private theorem sorted_gap_lt (Z : Fin N → ℝ) {i j : Fin N} (h : i < j) (r : ℝ) :
    orderedGap Z i j < r ↔ ∀ a b : Fin N, b.val = a.val + 1 →
      i.val ≤ a.val → a.val < j.val → Z b - Z a < r := by
  have ht := groupWeight_pos smoothTransition_cut (w := 1) zero_lt_one Z (1-r) i j
  have he : (1:ℝ)^4*(1-(1-r)*√1) = r := by simp
  simpa only [groupWeight,cutArray,ite_eq_right h.ne,
    cutWeight_pos smoothTransition_cut (w := 1) zero_lt_one,he,
    min_eq_left (show i.val ≤ j.val from h.le),max_eq_right (show i.val ≤ j.val from h.le)] using ht

private theorem ordered_gap_cut (Y : ι → ℝ) (e : Fin N ≃ ι)
    (hm : Monotone (Y ∘ e)) {i j : Fin N} (h : i < j) :
    orderFreeGap Y (e i) (e j) = orderedGap (Y ∘ e) i j := by
  apply eq_of_forall_gt_iff
  intro r
  rw [orderFreeGap_lt_iff Y (e.injective.ne h.ne),sorted_gap_lt _ h]
  constructor
  · intro ht a b hab hi hj
    let A := univ.filter fun x => e.symm x ≤ a
    have hA (x : ι) : x ∈ A ↔ e.symm x ≤ a := by simp [A]
    obtain ⟨u,hu,v,hv,hd⟩ := ht A
      ((hA _).mpr (by rw [e.symm_apply_apply]; exact hi))
      (fun hj' => by
        have h' := (hA _).mp hj'
        rw [e.symm_apply_apply] at h'
        exact (show a < j from hj).not_ge h')
    have hlu := hm ((hA u).mp hu)
    have hv' : a < e.symm v := lt_of_not_ge (fun hh => hv ((hA v).mpr hh))
    have huv := hm (show b ≤ e.symm v by omega)
    simp only [Function.comp_apply,e.apply_symm_apply] at hlu huv ⊢
    exact ((sub_le_sub huv hlu).trans (le_abs_self _)).trans_lt
      ((abs_sub_comm _ _).trans_lt hd)
  · intro ht A hi hj
    let S := (Icc i j).filter (fun a => e a ∈ A)
    have hs : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,h.le⟩,hi⟩⟩
    let a := S.max' hs
    obtain ⟨ha,ha'⟩ := mem_filter.mp (show a ∈ S from max'_mem S hs)
    obtain ⟨hl,hu⟩ := mem_Icc.mp ha
    have haj : a < j := lt_of_le_of_ne hu (fun he => hj (he ▸ ha'))
    let b : Fin N := ⟨a.val+1,by omega⟩
    have hab : b.val = a.val+1 := rfl
    have hb : e b ∉ A := by
      intro he
      have hb' : b ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,he⟩
      have hba : b ≤ a := le_max' S b hb'
      omega
    have hle : Y (e a) ≤ Y (e b) := hm (show a ≤ b by omega)
    refine ⟨e a,ha',e b,hb,?_⟩
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle)]
    exact ht a b hab hl haj

theorem orderFreeGap_eq_orderedGap (Y : ι → ℝ) (e : Fin N ≃ ι)
    (hm : Monotone (Y ∘ e)) (i j : Fin N) :
    orderFreeGap Y (e i) (e j) = orderedGap (Y ∘ e) i j := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact ordered_gap_cut Y e hm h
  · simp [orderedGap]
  · rw [orderFreeGap_symm,orderedGap_symm]
    exact ordered_gap_cut Y e hm h

/-- Continuity of the actual weights in the original label coordinates,
including changes of order at intersections of sorting regions. -/
theorem orderFreeWeight_continuous [DecidableEq ι] {H₀ : ℝ → ℝ}
    (hc : IsCutProfile H₀) (w : ℝ) (i j : ι) :
    Continuous (fun z : (ι → ℝ) × ℝ => cutArray H₀ w (orderFreeGap z.1) z.2 i j) := by
  by_cases he : i = j
  · simp only [cutArray,ite_eq_left he]
    exact continuous_const
  simp only [cutArray,ite_eq_right he,cutWeight]
  exact hc.smooth.continuous.comp
    (((continuous_const.sub ((orderFreeGap_continuous i j).comp continuous_fst)).div_const _).sub
      (continuous_snd.div_const _))

theorem orderFreeWeight_eq_groupWeight [DecidableEq ι] (H₀ : ℝ → ℝ) (w t : ℝ)
    (Y : ι → ℝ) (e : Fin N ≃ ι) (hm : Monotone (Y ∘ e)) (i j : Fin N) :
    cutArray H₀ w (orderFreeGap Y) t (e i) (e j) =
      groupWeight H₀ w (Y ∘ e) t i j := by
  simp only [groupWeight,cutArray,e.injective.eq_iff,orderFreeGap_eq_orderedGap Y e hm]

end Glass
