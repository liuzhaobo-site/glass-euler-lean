import Packets12

/-! §5. Marking on the actual finite history. Shock masses are the
surviving shares in the last row before the cut. Fan masses are charged
at birth once, even if observed many times, or partly cancelled. -/
noncomputable section
open Finset
namespace Glass.New12.Transfers

variable {ι : Type} [Fintype ι] {N : ℕ} (a : Transfers ι N)

theorem order_from {i j : ι} {k n : ℕ} (hkn : k ≤ n) (hn : n ≤ N)
    (hi : a.birth i ≤ k) (hj : a.birth j ≤ k)
    (pi : 0 < a.weight i n) (pj : 0 < a.weight j n)
    (he : a.kind i = a.kind j) (hl : a.loc k i ≤ a.loc k j) : a.loc n i ≤ a.loc n j := by
  obtain ⟨u,hu⟩ := a.cohort.death_after (i := i) hn pi
  obtain ⟨v,hv⟩ := a.cohort.death_after (i := j) hn pj
  have h := Forward12.same_family_order a.cohort.trace.order
    (i := (i,u)) (j := (j,v)) hkn hn hi hj hu hv he
    ((a.cohort.pos (i,u) k).le.trans (hl.trans (a.cohort.pos (j,v) k).symm.le))
  exact (a.cohort.pos (i,u) n).symm.le.trans (h.trans (a.cohort.pos (j,v) n).le)

end Glass.New12.Transfers

namespace Glass.Walk12.Chain
open New12 Initial12 Evolution12 Interaction12 StartRow12 Forward12
variable {γ δ ε C X : ℝ} {K : Set Point} {B m n : ℕ} {x : Chain} {a : SlabData}

/-- All closed flights up to the cut, including event faces and ties. -/
structure Obs (x : Chain) (n : ℕ) where
  k : ℕ
  t : ℝ
  index : k ≤ n
  time : t ∈ Set.Icc (x.t k) (x.t (k+1))
  stop : t ≤ 2

def Eligible (a : SlabData) (j : Fin a.m) : Prop :=
  orientation (a.f j) = -1 ∧ 2 ≤ slabPos a 0 j

def markCost (C : ℝ) (a : SlabData) := 16*(smallCost C a + residual a)
def lostCost (C : ℝ) (a : SlabData) := leakage C a + markCost C a

theorem Complete.cut_two (p : x.Complete γ δ ε C X K B m a) :
    ∃ n ≤ x.n, x.t n ≤ 2 ∧ 2 < x.t (n+1) ∧ ∀ k ≤ x.n, x.t k ≤ 2 → k ≤ n := by
  let D := (range (x.n+1)).filter fun k => x.t k ≤ 2
  have hd : D.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),
    by rw [p.walk.start]; norm_num⟩⟩
  let n := D.max' hd
  obtain ⟨hi,ht⟩ := mem_filter.mp (D.max'_mem hd)
  have hn : n ≤ x.n := Nat.le_of_lt_succ (mem_range.mp hi)
  have hmax (k) (hk : k ≤ x.n) (hu : x.t k ≤ 2) : k ≤ n :=
    D.le_max' k (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk),hu⟩)
  refine ⟨n,hn,ht,?_,hmax⟩
  rcases hn.eq_or_lt with h|h
  · rw [h,p.endtime]; norm_num
  exact lt_of_not_ge fun he => (Nat.not_succ_le_self _) (hmax _ h he)

namespace Base
open scoped Classical
variable (h : x.Base γ δ ε C X K B)

def survivors (n : ℕ) := univ.filter fun j : Fin (x.b 0).m =>
  Eligible (x.b 0) j ∧ 0 < h.labels.weight (h.key j) n

def leftOver (n : ℕ) (i : ↥(h.survivors n)) := h.labels.weight (h.key i.val) n

def shockAt (n : ℕ) (s : Obs x n) (i : ↥(h.survivors n)) :=
  h.path (h.key i.val) s.k s.t

def fanAt (n : ℕ) (s : Obs x n) (i : h.book.Key) := h.path i s.k s.t

def liveFans (n : ℕ) (s : Obs x n) := univ.filter fun i : h.book.Key =>
  h.labels.birth i ≤ s.k ∧ 0 < h.labels.weight i s.k ∧ h.labels.dir i = 1 ∧ ¬h.returned i

def fanCharge (i : h.book.Key) :=
  if h.labels.dir i = 1 ∧ ¬h.returned i then h.labels.amount i else 0

theorem fanCharge_nn (i : h.book.Key) : 0 ≤ h.fanCharge i := by
  unfold fanCharge
  split
  · exact h.labels.nonneg _
  exact le_rfl

theorem fan_total (sel : h.Selected m) (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1) :
    (∑ i, h.fanCharge i) ≤ smallCost C (x.b 0) + residual (x.b 0) := by
  have hh := h.rest sel hc hs h.returned
  rw [h.residual_eq,sum_filter] at hh
  exact hh

theorem survivor_data (n : ℕ) (i : ↥(h.survivors n)) :
    Eligible (x.b 0) i.val ∧ 0 < h.leftOver n i :=
  (mem_filter.mp i.property).2

theorem survivor_kind (n : ℕ) (i : ↥(h.survivors n)) :
    h.labels.kind (h.key i.val) = 2 := by
  have hd := (h.launch i.val).2.1.trans (h.survivor_data n i).1.1
  by_contra hn
  norm_num [Transfers.dir,hn] at hd

theorem survivor_live (n : ℕ) (i : ↥(h.survivors n)) (s : Obs x n) :
    0 < h.labels.weight (h.key i.val) s.k :=
  (h.survivor_data n i).2.trans_le (h.labels.decreasing _ s.index)

theorem path_le (hn : n ≤ x.n) (s : Obs x n) {i j : h.book.Key}
    (bi : h.labels.birth i ≤ s.k) (bj : h.labels.birth j ≤ s.k)
    (pi : 0 < h.labels.weight i s.k) (pj : 0 < h.labels.weight j s.k)
    (hl : h.labels.loc s.k i ≤ h.labels.loc s.k j) :
    h.path i s.k s.t ≤ h.path j s.k s.t := by
  have hk := s.index.trans hn
  have hi : h.labels.loc s.k i < (x.b s.k).m := h.record.rows.valid hk bi pi
  have hj : h.labels.loc s.k j < (x.b s.k).m := h.record.rows.valid hk bj pj
  obtain ⟨h₁,h₂⟩ := (h.rows s.k hk).faces
  have hm := between_faces h₁ h₂ s.t s.time
  simp [path,FrontHistory.position,G,hi,hj]
  exact hm (show (⟨_,hi⟩ : Fin (x.b s.k).m) ≤ ⟨_,hj⟩ from hl)

theorem ordered_rows (hn : n ≤ x.n) :
    Ordered (h.shockAt n) (h.fanAt n) (h.liveFans n) := by
  have bi (i : ↥(h.survivors n)) (s : Obs x n) : h.labels.birth (h.key i.val) ≤ s.k :=
    (h.key_data _).1.trans_le (Nat.zero_le _)
  constructor
  · intro s i j hij
    have hi := h.survivor_live n i s
    have hj := h.survivor_live n j s
    exact h.path_le hn s (bi i s) (bi j s) hi hj
      (h.labels.ordered (s.index.trans hn) (h.key_data _).1 (h.key_data _).1 hi hj
        ((h.survivor_kind n i).trans (h.survivor_kind n j).symm)
        (by rw [(h.key_data _).2,(h.key_data _).2]; exact hij))
  intro i j s t js jt hlt
  obtain ⟨bs,ps,ds,_⟩ := (mem_filter.mp js).2
  obtain ⟨bt,pt,_,_⟩ := (mem_filter.mp jt).2
  have hs := h.survivor_live n i s
  have ht := h.survivor_live n i t
  have hj : h.labels.kind j = 2 := by
    by_contra he
    norm_num [Transfers.dir,he] at ds
  have he := hj.trans (h.survivor_kind n i).symm
  rcases le_total s.k t.k with hst|hst
  · have hp := lt_of_not_ge fun hu => hlt.not_ge (h.path_le hn s (bi i s) bs hs ps hu)
    exact h.path_le hn t bt (bi i t) pt ht
      (h.labels.order_from hst (t.index.trans hn) bs (bi i s) pt ht he hp.le)
  by_contra! hgt
  have hp := lt_of_not_ge fun hu => hgt.not_ge (h.path_le hn t bt (bi i t) pt ht hu)
  exact hlt.not_ge (h.path_le hn s (bi i s) bs hs ps
    (h.labels.order_from hst (s.index.trans hn) (bi i t) bt hs ps he.symm hp.le))

structure Marks (n : ℕ) where
  bad : Finset ↥(h.survivors n)
  total : (∑ i ∈ bad, h.leftOver n i) ≤ markCost C (x.b 0)
  good : ∀ i ∉ bad,
    RightGood (h.leftOver n) h.fanCharge (h.shockAt n) (h.fanAt n) (h.liveFans n) i ∧
    LeftGood (h.leftOver n) h.fanCharge (h.shockAt n) (h.fanAt n) (h.liveFans n) i

theorem mark (hn : n ≤ x.n) (sel : h.Selected m) (hc : 0 ≤ C)
    (hs : 8*C*mass (x.b 0) ≤ 1) : Nonempty (h.Marks n) := by
  obtain ⟨A,hA,ha⟩ := mark_survivors (h.leftOver n) h.fanCharge (h.shockAt n)
    (h.fanAt n) (h.liveFans n) (fun i => (h.survivor_data n i).2.le)
    h.fanCharge_nn (h.ordered_rows hn)
  exact ⟨A,hA.trans (mul_le_mul_of_nonneg_left (h.fan_total sel hc hs) (by norm_num)),ha⟩

namespace Marks
variable {h} (M : h.Marks n)

def rejected := M.bad.image Subtype.val

def saved (j : Fin (x.b 0).m) :=
  if j ∈ M.rejected then 0 else h.labels.weight (h.key j) n

theorem kept (j : Fin (x.b 0).m) :
    0 ≤ M.saved j ∧ M.saved j ≤ h.labels.weight (h.key j) n := by
  unfold saved
  split <;> simp [h.labels.nn]

theorem saved_le (j : Fin (x.b 0).m) : M.saved j ≤ size ((x.b 0).f j) :=
  (M.kept j).2.trans ((h.labels.decreasing (h.key j) (Nat.zero_le n)).trans_eq (h.launch j).1)

theorem good_of_saved {j : Fin (x.b 0).m} (hj : Eligible (x.b 0) j) (hi : 0 < M.saved j) :
    ∃ i : ↥(h.survivors n), i.val = j ∧ i ∉ M.bad ∧ M.saved j = h.leftOver n i := by
  have hn : j ∉ M.rejected := by
    intro h'
    simp [saved,h'] at hi
  have ht := hi.trans_le (M.kept _).2
  refine ⟨⟨j,mem_filter.mpr ⟨mem_univ _,hj,ht⟩⟩,rfl,
    fun he => hn (mem_image_of_mem _ he),?_⟩
  simp [saved,hn,leftOver]

theorem removed :
    (∑ j ∈ M.rejected, h.labels.weight (h.key j) n) ≤ markCost C (x.b 0) := by
  rw [rejected,sum_image (fun _ _ _ _ he => Subtype.ext he)]
  exact M.total

theorem saved_loss (hn : n ≤ x.n) (ht : x.t n ≤ 2)
    (sel : h.Selected m) (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1)
    (D : Finset (Fin (x.b 0).m)) (hd : ∀ j ∈ D, Eligible (x.b 0) j) :
    (∑ j ∈ D, (size ((x.b 0).f j) - M.saved j)) ≤ lostCost C (x.b 0) := by
  have h₁ : (∑ j ∈ D, (size ((x.b 0).f j) - h.labels.weight (h.key j) n)) ≤
      leakage C (x.b 0) := by
    rw [sum_sub_distrib]
    exact h.row_loss sel hc hs hn ht D hd
  have h₂ : (∑ j ∈ D, (h.labels.weight (h.key j) n - M.saved j)) ≤
      markCost C (x.b 0) := by
    refine le_trans (le_of_eq ?_) ((sum_le_sum_of_subset_of_nonneg
      (show D.filter (fun j => j ∈ M.rejected) ⊆ M.rejected from
        fun _ hj => (mem_filter.mp hj).2) (fun j _ _ => h.labels.nn (h.key j) n)).trans M.removed)
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ M.rejected <;> simp [saved,hj]
  simpa only [lostCost,← sum_add_distrib,sub_add_sub_cancel] using add_le_add h₁ h₂

end Marks
end Base

theorem Complete.mark_two (p : x.Complete γ δ ε C X K B m a) :
    ∃ n ≤ x.n, x.t n ≤ 2 ∧ 2 < x.t (n+1) ∧ (∀ k ≤ x.n, x.t k ≤ 2 → k ≤ n) ∧
      Nonempty (p.walk.Marks n) := by
  obtain ⟨n,hn,ht,ht',hmax⟩ := p.cut_two
  refine ⟨n,hn,ht,ht',hmax,p.walk.mark hn p.selected p.coeff.le ?_⟩
  obtain ⟨u,hu⟩ := p.first
  rw [hu]
  exact p.small

end Glass.Walk12.Chain

namespace Glass.TrainMesh12.Layout
open New12 Initial12 Evolution12 Interaction12 StartRow12 Walk12 Walk12.Chain
variable {γ δ ε C X L V η b c : ℝ} {K : Set Point} {B m n N : ℕ} {x : Chain}
  {h : x.Base γ δ ε C X K B} {d : TrainData N c b} (q : Layout d L V η (x.b 0))
  (M : h.Marks n)

/-- Zero inputs have no physical slot. The fallback value is never
counted and merely provides a total map on the original cell indices. -/
def index (i : Fin N) := if hi : 0 < d.w i then q.trailer i hi else q.main

theorem index_inj : Set.InjOn q.index {i | 0 < d.w i} := by
  intro i hi j hj he
  change 0 < d.w i at hi
  change 0 < d.w j at hj
  simp only [index,dite_eq_left hi,dite_eq_left hj] at he
  rcases lt_trichotomy i j with h|h|h
  · exact ((q.order i j h hi hj).ne he.symm).elim
  · exact h
  exact ((q.order j i h hj hi).ne he).elim

theorem eligible (hη : η ≤ 1/2) (i : Fin N) (hi : 0 < d.w i) :
    Eligible (x.b 0) (q.index i) := by
  obtain ⟨_,hf,hs,_,hp⟩ := q.behind i hi
  rw [index,dite_eq_left hi]
  exact ⟨by simp [orientation,hf,hs],by linarith only [hη,(d.positions i).2,(abs_le.mp hp).1]⟩

def retained (i : Fin N) := if 0 < d.w i then M.saved (q.index i) else 0

theorem retained_nn (i : Fin N) : 0 ≤ q.retained M i := by
  unfold retained
  split
  · exact (M.kept _).1
  exact le_rfl

theorem unmarked (hη : η ≤ 1/2) (i : Fin N) (hi : 0 < q.retained M i) :
    0 < d.w i ∧ ∃ j : ↥(h.survivors n), j.val = q.index i ∧ j ∉ M.bad ∧
      q.retained M i = h.leftOver n j := by
  by_cases hw : 0 < d.w i
  · rw [retained,ite_eq_left hw] at hi ⊢
    exact ⟨hw,M.good_of_saved (q.eligible hη i hw) hi⟩
  simp [retained,hw] at hi

/-- The estimate is simultaneous over all original cells. It charges
the initial solver error, the total loss and the single marked set. -/
theorem retained_error (hn : n ≤ x.n) (ht : x.t n ≤ 2)
    (sel : h.Selected m) (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1) (hη : η ≤ 1/2) :
    (∑ i, |q.retained M i - d.w i|) ≤ L*b*(∑ i,d.w i) + lostCost C (x.b 0) := by
  let P := univ.filter fun i => 0 < d.w i
  have he (i) (hi : i ∈ P) : 0 < d.w i := (mem_filter.mp hi).2
  have hi : Set.InjOn q.index ↑P := q.index_inj.mono (fun _ h => he _ h)
  have hz : ∀ j ∈ P.image q.index, Eligible (x.b 0) j := by
    intro j hj
    obtain ⟨i,hp,rfl⟩ := mem_image.mp hj
    exact q.eligible hη i (he i hp)
  have h₁ := M.saved_loss hn ht sel hc hs _ hz
  rw [sum_image hi] at h₁
  refine le_trans ?_ (add_le_add le_rfl h₁)
  dsimp only [P]
  rw [sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rcases (d.nonneg i).eq_or_lt with hw|hw
  · simp [retained,← hw]
  have hp := (q.behind i hw).2.2.2.1
  have hl := M.saved_le (q.index i)
  have hh : |size ((x.b 0).f (q.index i))-d.w i| ≤ L*b*d.w i := by
    simpa only [index,dite_eq_left hw] using hp
  rw [retained,ite_eq_left hw,ite_eq_left hw,abs_le]
  constructor <;> linarith only [hl,(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem retained_bound (hn : n ≤ x.n) (ht : x.t n ≤ 2)
    (sel : h.Selected m) (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1)
    (hm : mass (x.b 0) ≤ 8*b+V) (hη : η ≤ 1/2) (hl : 0 ≤ L) (hb : 0 ≤ b) :
    (∑ i, |q.retained M i - d.w i|) ≤
      L*b*(Real.sqrt c*b) + 19*(8*C*(8*b+V)^2) + 17*V := by
  have hp := (q.budgets hη (D := 0) le_rfl hc hm).1
  have hr := q.positive_bound hη
  have he : leakage C (x.b 0) = 3*smallCost C (x.b 0) + residual (x.b 0) := by
    unfold leakage smallCost
    ring
  have hu := q.retained_error M hn ht sel hc hs hη
  unfold lostCost markCost at hu
  linarith only [hu,hp,hr,he,mul_le_mul_of_nonneg_left d.total (mul_nonneg hl hb)]

end Glass.TrainMesh12.Layout

namespace Glass.Walk12.Chain
open New12 Initial12 Evolution12 Interaction12 StartRow12 Forward12
variable {γ δ ε C X : ℝ} {K : Set Point} {B m n : ℕ} {x : Chain} {a : SlabData}

def signedMass (a : SlabData) (t z : ℝ) (P : ℝ → Prop) [DecidablePred P] :=
  ∑ j with orientation (a.f j) = z ∧ P (slabPos a t j), size (a.f j)

namespace Base
open scoped Classical
variable (h : x.Base γ δ ε C X K B)

theorem physical_sum (hn : n ≤ x.n) (s : Obs x n) (z : ℝ)
    (P : ℝ → Prop) [DecidablePred P] :
    signedMass (x.b s.k) s.t z P =
      ∑ i with h.labels.birth i ≤ s.k ∧ h.labels.dir i = z ∧ P (h.path i s.k s.t),
        h.labels.weight i s.k := by
  let Q := fun j : ℕ => if hj : j < (x.b s.k).m then
    orientation ((x.b s.k).f ⟨j,hj⟩) = z ∧ P (slabPos (x.b s.k) s.t ⟨j,hj⟩) else False
  have hk := s.index.trans hn
  have he : signedMass (x.b s.k) s.t z P =
      ∑ j : Fin (x.b s.k).m with Q j.val, size ((x.b s.k).f j) := by
    simp [signedMass,Q]
  rw [he,h.selected_mass s.k hk Q,sum_filter,sum_filter]
  apply sum_congr rfl
  intro i _
  rcases (h.labels.nn i s.k).eq_or_lt with hz|hz
  · simp [← hz]
  by_cases hi : h.labels.birth i ≤ s.k
  · obtain ⟨l,hl,ho,_⟩ := h.front i _ hk hi hz
    simp [Q,hi,path,hl,ho,FrontHistory.position,G]
  simp [hi]

/-- The terminal portions cannot overcount even a merged shock. -/
theorem physical_shocks (hn : n ≤ x.n) (s : Obs x n)
    (P : ℝ → Prop) [DecidablePred P] :
    (∑ i with P (h.shockAt n s i), h.leftOver n i) ≤
      signedMass (x.b s.k) s.t (-1) P := by
  let f (i : ↥(h.survivors n)) := h.key i.val
  have hi : Function.Injective f := by
    intro i j he
    exact Subtype.ext (Fin.ext ((h.key_data i.val).2.symm.trans
      ((congrArg h.labels.start he).trans (h.key_data j.val).2)))
  let D := univ.filter fun i => P (h.shockAt n s i)
  rw [h.physical_sum hn s]
  refine le_trans (b := ∑ u ∈ D.image f, h.labels.weight u s.k) ?_ ?_
  · rw [sum_image hi.injOn]
    exact sum_le_sum fun i _ => h.labels.decreasing (h.key i.val) s.index
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => h.labels.nn i _)
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨mem_univ _,(h.key_data _).1.trans_le (Nat.zero_le _),
    (h.launch _).2.1.trans (h.survivor_data n j).1.1,(mem_filter.mp hj).2⟩

/-- The old return fan is excluded only for observations to its right.
Physical mass here is the *remaining* mass, bounded by the marked birth charge. -/
theorem physical_fans (hn : n ≤ x.n) (s : Obs x n)
    (P : ℝ → Prop) [DecidablePred P] (hP : ∀ y, P y → 1/2+5/4*s.t < y) :
    signedMass (x.b s.k) s.t 1 P ≤
      ∑ i ∈ h.liveFans n s with P (h.fanAt n s i), h.fanCharge i := by
  rw [h.physical_sum hn s,sum_filter,sum_filter,liveFans,sum_filter]
  apply sum_le_sum
  intro i _
  split
  · rename_i ht
    obtain ⟨hb,hd,hy⟩ := ht
    rcases (h.labels.nn i s.k).eq_or_lt with hp|hp
    · rw [← hp]
      split_ifs <;> first | exact le_rfl | exact h.fanCharge_nn _
    have hh : ¬ h.returned i := by
      intro ha
      obtain ⟨hi,hk⟩ := h.return_data _ ha
      have hu := (h.cone _ hi hk s.k (s.index.trans hn) hp s.time.1).2
      linarith only [hu,hP _ hy,ha.2.2]
    rw [ite_eq_left ⟨hb,hp,hd,hh⟩,fanAt,ite_eq_left hy,fanCharge,ite_eq_left ⟨hd,hh⟩]
    exact h.labels.decreasing i (Nat.zero_le _)
  split_ifs <;> first | exact le_rfl | exact h.fanCharge_nn _

theorem shock_strip (hn : n ≤ x.n) (s : Obs x n) (i : ↥(h.survivors n)) :
    1/2+5/4*s.t < h.shockAt n s i - 1/4 := by
  have hh := (h.cone _ (h.key_data i.val).1 (h.survivor_kind n i) s.k (s.index.trans hn)
    (h.survivor_live n i s) s.time.1).1
  rw [(h.launch _).2.2] at hh
  unfold shockAt
  linarith only [hh,s.stop,(h.survivor_data n i).1.2]

variable {h} (M : h.Marks n)
theorem Marks.right (hn : n ≤ x.n) (s : Obs x n)
    {i : ↥(h.survivors n)} (hi : i ∉ M.bad) {y : ℝ} (hy : h.shockAt n s i ≤ y) :
    8*signedMass (x.b s.k) s.t 1 (fun z => h.shockAt n s i < z ∧ z ≤ y) ≤
      signedMass (x.b s.k) s.t (-1) (fun z => h.shockAt n s i ≤ z ∧ z ≤ y) := by
  have hp := h.physical_fans hn s (fun z => h.shockAt n s i < z ∧ z ≤ y)
    (fun z hz => by linarith only [h.shock_strip hn s i,hz.1])
  exact (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 8)).trans
    (((M.good i hi).1 s y hy).trans (h.physical_shocks hn s
      (fun z => h.shockAt n s i ≤ z ∧ z ≤ y)))

theorem Marks.left (hn : n ≤ x.n) (s : Obs x n)
    {i : ↥(h.survivors n)} (hi : i ∉ M.bad) {y : ℝ}
    (hl : h.shockAt n s i - 1/4 ≤ y) (hy : y ≤ h.shockAt n s i) :
    8*signedMass (x.b s.k) s.t 1 (fun z => y ≤ z ∧ z < h.shockAt n s i) ≤
      signedMass (x.b s.k) s.t (-1) (fun z => y ≤ z ∧ z ≤ h.shockAt n s i) := by
  have hp := h.physical_fans hn s (fun z => y ≤ z ∧ z < h.shockAt n s i)
    (fun z hz => (h.shock_strip hn s i).trans_le (hl.trans hz.1))
  exact (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 8)).trans
    (((M.good i hi).2 s y hy).trans (h.physical_shocks hn s
      (fun z => y ≤ z ∧ z ≤ h.shockAt n s i)))

/-- Interface to the physical telescoping estimate along one row.
For either side the fans use the open end at the observed shock. -/
def PhysicalSlice (a : SlabData) (t p : ℝ) (c : ℝ → ℝ) (v L R y : ℝ) : Prop :=
  (p < y → c y - v ≤ R +
    2*L*signedMass a t 1 (fun z => p < z ∧ z ≤ y) -
    L*signedMass a t (-1) (fun z => p ≤ z ∧ z ≤ y)/4) ∧
  (y < p → v - c y ≤ R +
    2*L*signedMass a t 1 (fun z => y ≤ z ∧ z < p) -
    L*signedMass a t (-1) (fun z => y ≤ z ∧ z ≤ p)/4)

theorem to_slice (hn : n ≤ x.n) (s : Obs x n) (i : ↥(h.survivors n))
    {c : ℝ → ℝ} {v L R y : ℝ} (hL : 0 ≤ L) (hy : h.shockAt n s i - 1/4 ≤ y)
    (hp : PhysicalSlice (x.b s.k) s.t (h.shockAt n s i) c v L R y) :
    Slice (h.leftOver n) h.fanCharge (h.shockAt n) (h.fanAt n) (h.liveFans n) i s c v L R y := by
  have ht := h.shock_strip hn s i
  constructor
  · intro hx
    have h₁ := h.physical_fans hn s (fun z => h.shockAt n s i < z ∧ z ≤ y)
      (fun z hz => by linarith only [ht,hz.1])
    have h₂ := h.physical_shocks hn s (fun z => h.shockAt n s i ≤ z ∧ z ≤ y)
    exact (hp.1 hx).trans (sub_le_sub
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by positivity)))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hL) (by norm_num)))
  intro hx
  have h₁ := h.physical_fans hn s (fun z => y ≤ z ∧ z < h.shockAt n s i)
    (fun z hz => ht.trans_le (hy.trans hz.1))
  have h₂ := h.physical_shocks hn s (fun z => y ≤ z ∧ z ≤ h.shockAt n s i)
  exact (hp.2 hx).trans (sub_le_sub
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by positivity)))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hL) (by norm_num)))

end Base
end Glass.Walk12.Chain



