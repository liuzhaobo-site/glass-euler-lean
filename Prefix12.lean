import History12

namespace Glass.New12
noncomputable section
namespace Cohort
variable {ι κ : Type} [Fintype ι] [Fintype κ] {N M : ℕ}
  {a : Cohort ι N} {b : Cohort κ M}

/-- A later prefix may allocate additional cohorts and split old ones.
The relation records equality of the observed sites, not identity of labels. -/
structure Same (a : Cohort ι N) (b : Cohort κ M) where
  rel : ι → κ → Prop
  born : ∀ i j, rel i j → a.birth i = b.birth j
  events : ∀ k < N, a.s k = b.s k
  forth : ∀ k ≤ N, ∀ l i, a.Present k l i → ∃ j, b.Present k l j ∧ rel i j
  back : ∀ k ≤ N, ∀ l j, b.Present k l j → ∃ i, a.Present k l i ∧ rel i j

namespace Same
variable (h : Same a b)

theorem lowest_eq (k : ℕ) (hk : k ≤ N) (l : ℕ)
    (ha : ∀ i j, h.rel i j → a.level k i = b.level k j) :
    a.lowest (a.level k) k l = b.lowest (b.level k) k l := by
  have iff : (a.live k l).Nonempty ↔ (b.live k l).Nonempty := by
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨j,hj,_⟩ := h.forth k hk l i (a.mem_live.mp hi)
      exact ⟨j,b.mem_live.mpr hj⟩
    · rintro ⟨j,hj⟩
      obtain ⟨i,hi,_⟩ := h.back k hk l j (b.mem_live.mp hj)
      exact ⟨i,a.mem_live.mpr hi⟩
  by_cases hm : (a.live k l).Nonempty
  · obtain ⟨i,hi,hg⟩ := a.low_at (a.level k) hm
    obtain ⟨j,hj,he⟩ := b.low_at (b.level k) (iff.mp hm)
    obtain ⟨y,hy,hiy⟩ := h.forth k hk l i hi
    obtain ⟨x,hx,hxj⟩ := h.back k hk l j hj
    exact le_antisymm ((a.low_le _ hx).trans_eq ((ha _ _ hxj).trans he))
      ((b.low_le _ hy).trans_eq ((ha _ _ hiy).symm.trans hg))
  · rw [lowest,lowest,dite_eq_right hm,dite_eq_right (mt iff.mpr hm)]

theorem levels (k : ℕ) (hk : k ≤ N) (i j) (hij : h.rel i j) :
    a.level k i = b.level k j := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih =>
    have le : k ≤ N := by omega
    rw [level,level,h.born i j hij,h.lowest_eq k le _ (ih le),
      h.lowest_eq k le _ (ih le),h.events k hk,ih le i j hij]

include h in
theorem equal (k : ℕ) (hk : k ≤ N) (l : ℕ) :
    a.lowest (a.level k) k l = b.lowest (b.level k) k l :=
  h.lowest_eq k hk l (h.levels k hk)

end Same
end Cohort

namespace Transfers
variable {ι κ : Type} [Fintype ι] [Fintype κ] {N M : ℕ}
  {a : Transfers ι N} {b : Transfers κ M}

structure Extend (a : Transfers ι N) (b : Transfers κ M) where
  le : N ≤ M
  sp : ∀ k < N, a.s k = b.s k
  pay : ∀ k < N, a.keep k = b.keep k
  add : ∀ i, ∃ j, a.birth i = b.birth j ∧ a.start i = b.start j ∧ a.amount i = b.amount j
  old : ∀ j, b.birth j ≤ N → ∃ i, a.birth i = b.birth j ∧ a.start i = b.start j ∧ a.amount i = b.amount j

namespace Extend
variable (h : Extend a b)
include h

omit [Fintype ι] [Fintype κ] in
theorem preserve (k : ℕ) (hk : k ≤ N) (i j) (hb : a.birth i = b.birth j)
    (hs : a.start i = b.start j) (ha : a.amount i = b.amount j) :
    a.loc k i = b.loc k j ∧ a.weight i k = b.weight j k := by
  induction k with
  | zero => exact ⟨hs,ha⟩
  | succ k ih =>
    obtain ⟨hl,hw⟩ := ih (by omega)
    constructor
    · unfold loc at hl ⊢
      simp only [site,hb,hs,hl,h.sp k hk]
    · rw [weight,weight,ite_eq_left (show k < N from hk),ite_eq_left (show k < M from lt_of_lt_of_le hk h.le),
        h.pay k hk,hb,hl,hw]

def same (h : Extend a b) : Cohort.Same a.cohort b.cohort where
  rel i j := a.birth i = b.birth j ∧ a.start i = b.start j ∧ a.amount i = b.amount j
  born _ _ e := e.1
  events := h.sp
  forth k hk l i hi := by
    obtain ⟨j,hb,hs,ha⟩ := h.add i
    obtain ⟨hl,hw⟩ := h.preserve k hk i j hb hs ha
    exact ⟨j,⟨hb.symm.trans_le hi.1,hi.2.1.trans_eq hw,hl.symm.trans hi.2.2⟩,hb,hs,ha⟩
  back k hk l j hj := by
    obtain ⟨i,hb,hs,ha⟩ := h.old j (hj.1.trans hk)
    obtain ⟨hl,hw⟩ := h.preserve k hk i j hb hs ha
    exact ⟨i,⟨hb.trans_le hj.1,hj.2.1.trans_eq hw.symm,hl.trans hj.2.2⟩,hb,hs,ha⟩
end Extend
end Transfers
end
end Glass.New12

namespace Glass.New12.Births
variable {G G' : FrontHistory} {B : ℕ}
    {z : Births G.N B} {u : Routing G.N} {z' : Births G'.N B} {u' : Routing G'.N}

theorem stable_order (ext : Transfers.Extend (z.track u) (z'.track u'))
    (k : ℕ) (hk : k < G.N) :
    orderAt (G := G) z u k = orderAt (G := G') z' u' k := by
  have he : u.s k = u'.s k := ext.sp k hk
  unfold orderAt
  dsimp only
  rw [ext.same.equal k hk.le,ext.same.equal k hk.le,he]

theorem extendTrack (le : G.N ≤ G'.N)
    (sp : ∀ k < G.N, u.s k = u'.s k)
    (pay : ∀ k < G.N, u.keep k = u'.keep k)
    (fund : ∀ k ≤ G.N, z.fund k = z'.fund k) :
    Transfers.Extend (z.track u) (z'.track u') where
  le := le
  sp := sp
  pay := pay
  add i := by
    have hi : z.time i ≤ G.N := (z.track u).born i
    have hp := z.pos i
    unfold value at hp
    rw [fund _ hi] at hp
    obtain ⟨j,ht,hs⟩ := z'.make (hi.trans le) hp
    refine ⟨j,ht.symm,hs.symm,?_⟩
    change z.value i = z'.value j
    rw [value,value,ht,hs,fund _ hi]
  old j hj := by
    change z'.time j ≤ G.N at hj
    have hp := z'.pos j
    unfold value at hp
    rw [← fund _ hj] at hp
    obtain ⟨i,ht,hs⟩ := z.make hj hp
    refine ⟨i,ht,hs,?_⟩
    change z.value i = z'.value j
    rw [value,value,ht,hs,fund _ hj]

end Glass.New12.Births

