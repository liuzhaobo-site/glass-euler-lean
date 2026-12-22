import Inherit12
import Rows12

namespace Glass.New12
open Finset Interaction12 Evolution12 Initial12
noncomputable section
namespace Replace
variable {b : SlabData} {t : ℝ} {s : Splice} (d : Replace b t s)

structure Portions (d : Replace b t s) where
  L : ℝ
  R : ℝ
  fresh : Fin s.w → ℝ
  left : L ∈ Set.Icc (0:ℝ) 1
  right : R ∈ Set.Icc (0:ℝ) 1
  fitsL : 0 < L → s.left < s.w
  fitsR : 0 < R → s.right < s.w
  size_eq : ∀ i, size (d.localFront i) =
    (if i.val = s.left then L * atSite b s.k else 0) +
    (if i.val = s.right then R * atSite b (s.k+1) else 0) + fresh i

namespace Portions
variable {d} (p : Portions d)
def rate (j : ℕ) : ℝ := if j = s.k then p.L else if j = s.k+1 then p.R else 1
def born (j : ℕ) : ℝ :=
  if h : s.k ≤ j ∧ j < s.k+s.w then p.fresh ⟨j-s.k,by omega⟩ else 0
def push (D : Finset ℕ) (j : ℕ) :=
  ∑ i ∈ D, if s.shift i = j then p.rate i * atSite b i else 0

theorem within {i : ℕ} (hp : 0 < p.rate i) : s.fits i := by
  constructor
  · rintro rfl
    exact p.fitsL (by simpa [rate] using hp)
  · rintro rfl
    exact p.fitsR (by simpa [rate] using hp)
theorem outside {j : ℕ} (hj : j < s.k ∨ s.k+s.w ≤ j) (i : ℕ) (he : s.shift i = j)
    (hn : p.rate i ≠ 0) :
    i = (if j < s.k then j else j-s.w+2) ∧ p.rate i = 1 := by
  by_cases hi : i = s.k
  · subst i
    have ha := p.fitsL (lt_of_le_of_ne p.left.1 (Ne.symm (by simpa [rate] using hn)))
    simp [Splice.shift] at he
    omega
  by_cases hi' : i = s.k+1
  · subst i
    have ha := p.fitsR (lt_of_le_of_ne p.right.1 (Ne.symm (by simpa [rate] using hn)))
    simp [Splice.shift] at he
    omega
  simp only [rate,ite_eq_right hi,ite_eq_right hi',and_true]
  simp only [Splice.shift,ite_eq_right hi,ite_eq_right hi'] at he
  split_ifs at he ⊢ <;> omega

theorem middle (D : Finset ℕ) (hD : range b.m ⊆ D) (q : Fin s.w) :
    p.push D (s.k+q.val) =
    (if q.val = s.left then p.L * atSite b s.k else 0) +
    (if q.val = s.right then p.R * atSite b (s.k+1) else 0) := by
  have hr := d.room
  have hl : s.k ∈ D := hD (mem_range.mpr (by omega))
  have hu : s.k+1 ∈ D := hD (mem_range.mpr (by omega))
  unfold push
  rw [← add_sum_erase _ _ hl,← add_sum_erase _ _ (mem_erase.mpr ⟨Nat.succ_ne_self _,hu⟩)]
  have hz : (∑ i ∈ (D.erase s.k).erase (s.k+1),
      if s.shift i = s.k+q.val then p.rate i * atSite b i else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp only [mem_erase] at hi
    apply ite_eq_right
    unfold Splice.shift
    split_ifs <;> omega
  rw [hz,add_zero]
  simp [rate,Splice.shift,eq_comm]
theorem sides (D : Finset ℕ) (hD : range b.m ⊆ D) {j : ℕ}
    (hj : j < s.k ∨ s.k+s.w ≤ j) :
    p.push D j = atSite b (if j < s.k then j else j-s.w+2) := by
  let n := if j < s.k then j else j-s.w+2
  have hs : s.shift n = j := by unfold Splice.shift n; split_ifs <;> omega
  have ht : p.rate n = 1 := by unfold rate n; split_ifs <;> first | rfl | omega
  unfold push
  rw [sum_eq_single n]
  · rw [ite_eq_left hs,ht,one_mul]
  · intro i _ hi
    split
    next he =>
      have hz : p.rate i = 0 := by
        by_contra hn
        exact hi (p.outside hj i he hn).1
      rw [hz,zero_mul]
    · rfl
  · intro hn
    have hge : ¬n < b.m := fun h => hn (hD (mem_range.mpr h))
    simp [atSite,hge]

theorem balance (D : Finset ℕ) (hD : range b.m ⊆ D) (j : ℕ) :
    atSite d.row j = p.push D j + p.born j := by
  have hr := d.room
  by_cases hm : s.k ≤ j ∧ j < s.k+s.w
  · let q : Fin s.w := ⟨j-s.k,by omega⟩
    have eq : s.k+q.val = j := by dsimp [q]; omega
    have hq := p.middle D hD q
    rw [eq] at hq
    rw [hq,born,dite_eq_left hm,← p.size_eq q]
    simp [atSite,row,front',len,hm.1.not_gt,hm.2,show j < b.m-2+s.w by omega,q]
  · rw [p.sides D hD (by omega),born,dite_eq_right hm,add_zero]
    simp only [atSite,row,front',len]
    split_ifs <;> first | rfl | omega

theorem rate_mem (i : ℕ) : p.rate i ∈ Set.Icc (0:ℝ) 1 := by
  unfold rate
  split
  · exact p.left
  split
  · exact p.right
  exact ⟨zero_le_one,le_rfl⟩

end Portions
end Replace
end
end Glass.New12

namespace Glass.Inherit12.Transfer
open New12 Initial12 Interaction12 Evolution12
variable {γ δ ε C t : ℝ} {K : Set Point} {b : SlabData} {u v : Fin b.m}
  {hi : Incident b t u v} {h : RowOK γ δ K b} {simple : Bool}
  {U : Update γ δ ε C K simple hi h} (T : Transfer U)

noncomputable def parts : Replace.Portions U.d where
  L := T.l
  R := T.r
  fresh := T.fresh
  left := T.hl
  right := T.hr
  fitsL hp := (T.left hp).1.1 rfl
  fitsR hp := (T.right hp).1.2 hi.1
  size_eq i := by
    have he : atSite b (splice hi h U.F).k = size (b.f u) := by simp [atSite,splice]
    have hf : atSite b ((splice hi h U.F).k+1) = size (b.f v) := by
      change atSite b (u.val+1) = _
      rw [← hi.1]
      simp [atSite]
    rw [he,hf]
    exact T.exactSize i

theorem balance (D : Finset ℕ) (hD : Finset.range b.m ⊆ D) (j : ℕ) :
    atSite U.d.row j = T.parts.push D j + T.parts.born j :=
  T.parts.balance D hD j

end Glass.Inherit12.Transfer
