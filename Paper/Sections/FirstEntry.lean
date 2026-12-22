import Paper.Sections.GroupGeometry
import Mathlib.Topology.Order.Monotone

/-! §9.1. First entry by a whole active group, including entry exactly
at a cut. Members that split away before entry need not be inside. -/
noncomputable section
open Set
namespace Glass

variable {ι : Type*}

def Entered (p : ℝ → ι → ι → ℝ) (inside : ι → ℝ → Prop) (i : ι) (t : ℝ) : Prop :=
  ∀ j, 0 < p t i j → inside j t

def firstEntry (H : ℝ) (p : ℝ → ι → ι → ℝ) (inside : ι → ℝ → Prop) (i : ι) :=
  sInf {t ∈ Icc 0 H | Entered p inside i t}

def entryGroup (H : ℝ) (p : ℝ → ι → ι → ℝ) (inside : ι → ℝ → Prop) (i j : ι) : Prop :=
  firstEntry H p inside i = firstEntry H p inside j ∧
    0 < p (firstEntry H p inside i) i j

open Classical in
def entryClass [Fintype ι] (H : ℝ) (p : ℝ → ι → ι → ℝ) (inside : ι → ℝ → Prop)
    (i : ι) : Finset ι :=
  Finset.univ.filter (fun j => 0 < p (firstEntry H p inside i) i j)

structure EntrySystem (H : ℝ) (p : ℝ → ι → ι → ℝ) (inside : ι → ℝ → Prop) : Prop where
  nonneg : 0 ≤ H
  equiv : ∀ t ∈ Icc 0 H, Equivalence (fun i j => 0 < p t i j)
  earlier : ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, s ≤ t → ∀ i j, 0 < p t i j → 0 < p s i j
  cont : ∀ i j, ContinuousOn (fun t => p t i j) (Icc 0 H)
  closed : ∀ i, IsClosed {t ∈ Icc 0 H | inside i t}
  stays : ∀ i, ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, s ≤ t → inside i s → inside i t

theorem group_entry_system {N : ℕ} {H w : ℝ} {H₀ : ℝ → ℝ} {Y : Fin N → ℝ}
    {inside : Fin N → ℝ → Prop} (hH : 0 ≤ H) (hc : IsCutProfile H₀) (hw : 0 < w)
    (hcl : ∀ i, IsClosed {t ∈ Icc 0 H | inside i t})
    (hs : ∀ i, ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, s ≤ t → inside i s → inside i t) :
    EntrySystem H (groupWeight H₀ w Y) inside where
  nonneg := hH
  equiv t _ := group_equivalence hc hw Y t
  earlier _ _ _ _ hst _ _ := group_earlier hc hw hst
  cont i j := (groupWeight_smooth hc w Y i j).continuous.continuousOn
  closed := hcl
  stays := hs

namespace EntrySystem
variable {H s t : ℝ} {p : ℝ → ι → ι → ℝ} {inside : ι → ℝ → Prop}
  {i j : ι} (h : EntrySystem H p inside)
include h

theorem entered_closed (i : ι) : IsClosed {t ∈ Icc 0 H | Entered p inside i t} := by
  have he : {t ∈ Icc 0 H | Entered p inside i t} = Icc 0 H ∩
      ⋂ j, ({t ∈ Icc 0 H | p t i j ≤ 0} ∪ {t ∈ Icc 0 H | inside j t}) := by
    ext t
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_union]
    constructor
    · rintro ⟨ht,he⟩
      refine ⟨ht,fun j => ?_⟩
      rcases le_or_gt (p t i j) 0 with hj|hj
      · exact Or.inl ⟨ht,hj⟩
      · exact Or.inr ⟨ht,he j hj⟩
    · rintro ⟨ht,he⟩
      refine ⟨ht,fun j hj => ?_⟩
      exact ((he j).resolve_left (fun h' => hj.not_ge h'.2)).2
  rw [he]
  exact isClosed_Icc.inter (isClosed_iInter fun j =>
    (isClosed_Icc.isClosed_le (h.cont i j) continuousOn_const).union (h.closed j))

theorem entered_later (hs : s ∈ Icc 0 H) (ht : t ∈ Icc 0 H) (hst : s ≤ t)
    (hi : Entered p inside i s) : Entered p inside i t :=
  fun j hj => h.stays j s hs t ht hst (hi j (h.earlier s hs t ht hst i j hj))

theorem entered_same (ht : t ∈ Icc 0 H) (hi : Entered p inside i t)
    (hp : 0 < p t i j) : Entered p inside j t :=
  fun k hk => hi k ((h.equiv t ht).trans hp hk)

/-- The infimum gives an actual first entry, not just a right-hand limit. -/
theorem first_least (ht : t ∈ Icc 0 H) (hi : Entered p inside i t) :
    IsLeast {s ∈ Icc 0 H | Entered p inside i s} (firstEntry H p inside i) :=
  (h.entered_closed i).isLeast_csInf ⟨t,ht,hi⟩ ⟨0,fun _ hs => hs.1.1⟩

theorem entered_iff (hi : Entered p inside i H) (ht : t ∈ Icc 0 H) :
    Entered p inside i t ↔ firstEntry H p inside i ≤ t := by
  have hh := h.first_least (right_mem_Icc.mpr h.nonneg) hi
  exact ⟨fun he => hh.2 ⟨ht,he⟩,fun hle => h.entered_later hh.1.1 ht hle hh.1.2⟩

/-- At a later common time it suffices that one of the two leaves has
entered: the group of the other one is then the very same group. -/
theorem same_first (ht : t ∈ Icc 0 H) (hi : Entered p inside i t)
    (hp : 0 < p t i j) : entryGroup H p inside i j := by
  have ha := h.first_least ht hi
  have hb := h.first_least ht (h.entered_same ht hi hp)
  have h₁ := h.earlier _ ha.1.1 t ht (ha.2 ⟨ht,hi⟩) i j hp
  have h₂ := h.earlier _ hb.1.1 t ht (hb.2 ⟨ht,h.entered_same ht hi hp⟩) j i
    ((h.equiv t ht).symm hp)
  exact ⟨le_antisymm (ha.2 ⟨hb.1.1,h.entered_same hb.1.1 hb.1.2 h₂⟩)
    (hb.2 ⟨ha.1.1,h.entered_same ha.1.1 ha.1.2 h₁⟩),h₁⟩

/-- First-entry equivalence, restricted to the final entrants. -/
theorem first_equivalence :
    Equivalence (fun i j : {i // Entered p inside i H} =>
      entryGroup H p inside i.val j.val) := by
  have he (i : {i // Entered p inside i H}) :=
    h.equiv _ (h.first_least (right_mem_Icc.mpr h.nonneg) i.property).1.1
  constructor
  · intro i
    exact ⟨rfl,(he i).refl _⟩
  · intro i j hij
    refine ⟨hij.1.symm,?_⟩
    rw [← hij.1]
    exact (he i).symm hij.2
  · intro i j k hij hjk
    refine ⟨hij.1.trans hjk.1,(he i).trans hij.2 ?_⟩
    rw [hij.1]
    exact hjk.2

variable [Fintype ι]

theorem member_iff (hi : Entered p inside i H) :
    j ∈ entryClass H p inside i ↔ entryGroup H p inside i j := by
  classical
  simp only [entryClass,Finset.mem_filter,Finset.mem_univ,true_and]
  have ha := h.first_least (right_mem_Icc.mpr h.nonneg) hi
  exact ⟨fun hj => h.same_first ha.1.1 ha.1.2 hj,fun hj => hj.2⟩

theorem member_entered (hi : Entered p inside i H) (hj : j ∈ entryClass H p inside i) :
    Entered p inside j H := by
  have ht := right_mem_Icc.mpr h.nonneg
  have ha := h.first_least ht hi
  exact h.entered_later ha.1.1 ht ha.1.1.2
    (h.entered_same ha.1.1 ha.1.2 ((h.member_iff hi).mp hj).2)

theorem class_eq_iff (hi : Entered p inside i H) (hj : Entered p inside j H) :
    entryClass H p inside i = entryClass H p inside j ↔ entryGroup H p inside i j := by
  classical
  have ha := h.first_least (right_mem_Icc.mpr h.nonneg) hi
  have he := h.equiv _ ha.1.1
  constructor
  · intro hclass
    have hmem : j ∈ entryClass H p inside j :=
      (h.member_iff hj).mpr ⟨rfl,(h.equiv _ (h.first_least (right_mem_Icc.mpr h.nonneg) hj).1.1).refl j⟩
    rw [← hclass] at hmem
    exact (h.member_iff hi).mp hmem
  · intro hg
    ext k
    simp only [entryClass,Finset.mem_filter,Finset.mem_univ,true_and,← hg.1]
    exact ⟨fun hk => he.trans (he.symm hg.2) hk,fun hk => he.trans hg.2 hk⟩

theorem contributing_pair (ht : t ∈ Icc 0 H) (hi : Entered p inside i t)
    (hp : 0 < p t i j) :
    entryClass H p inside i = entryClass H p inside j ∧
      firstEntry H p inside i = firstEntry H p inside j ∧ firstEntry H p inside i ≤ t := by
  have hfinal := h.entered_later ht (right_mem_Icc.mpr h.nonneg) ht.2 hi
  have hg := h.same_first ht hi hp
  have hj := h.entered_later ht (right_mem_Icc.mpr h.nonneg) ht.2 (h.entered_same ht hi hp)
  exact ⟨(h.class_eq_iff hfinal hj).mpr hg,hg.1,(h.first_least ht hi).2 ⟨ht,hi⟩⟩

end EntrySystem

variable {N : ℕ} {H w t c : ℝ} {H₀ : ℝ → ℝ} {Y : Fin N → ℝ} {i j : Fin N}

theorem threshold_entry_system (hH : 0 ≤ H) (hc : IsCutProfile H₀) (hw : 0 < w)
    {F : Fin N → ℝ → ℝ} (hcont : ∀ i, ContinuousOn (F i) (Icc 0 H))
    (hanti : ∀ i, AntitoneOn (F i) (Icc 0 H)) :
    EntrySystem H (groupWeight H₀ w Y) (fun i t => F i t ≤ c) :=
  group_entry_system hH hc hw (fun i => isClosed_Icc.isClosed_le (hcont i) continuousOn_const)
    (fun i _ hs _ ht hst he => (hanti i hs ht hst).trans he)

/-- At a nonzero cut-rate term there has been no separation of the pair. -/
theorem entry_cut_pair {inside : Fin N → ℝ → Prop}
    (h : EntrySystem H (groupWeight H₀ w Y) inside)
    (hc : IsCutProfile H₀) (hw : 0 < w) (ht : t ∈ Icc 0 H)
    (hi : Entered (groupWeight H₀ w Y) inside i t)
    (hd : deriv (fun s => groupWeight H₀ w Y s i j) t ≠ 0) :
    entryClass H (groupWeight H₀ w Y) inside i = entryClass H (groupWeight H₀ w Y) inside j ∧
    firstEntry H (groupWeight H₀ w Y) inside i = firstEntry H (groupWeight H₀ w Y) inside j ∧
    firstEntry H (groupWeight H₀ w Y) inside i ≤ t :=
  h.contributing_pair ht hi (by
    by_contra hn
    exact hd (group_cross_zero hc hw hn).2)

end Glass
