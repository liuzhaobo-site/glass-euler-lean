import PhysicalSlice12
import Fresh12
import MarkRows12
import MainPath12
noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace Glass.Walk12.Chain.Base
open New12 Initial12 Evolution12 Interaction12 Forward12
variable {γ δ ε C X D T ν : ℝ} {K : Set Point} {B : ℕ} {x : Chain}
    (h : x.Base γ δ ε C X K B) {Y Z : ℝ → ℝ}

def transverse (i : h.book.Key) (k : ℕ) (t : ℝ) :=
  if h.labels.kind i = 3 then h.path i k t - 2*t else h.path i k t

theorem transverse_step (i : h.book.Key) (hd : h.labels.dir i = 0)
    {j k : ℕ} (hb : h.labels.birth i ≤ j) (hjk : j ≤ k) (hk : k ≤ x.n)
    (hp : 0 < h.labels.weight i k) {s t : ℝ} (hs : s ≤ x.t (j+1))
    (ht : x.t k ≤ t) (hst : s ≤ t) :
    if h.labels.kind i = 3 then h.transverse i k t = h.transverse i j s
    else h.transverse i k t ≤ h.transverse i j s := by
  have fly (l : ℕ) (hl : l ≤ x.n) (hlb : h.labels.birth i ≤ l)
      (hlp : 0 < h.labels.weight i l) (u v : ℝ) (hu : u ≤ v) :
      if h.labels.kind i = 3 then h.transverse i l v = h.transverse i l u
      else h.transverse i l v ≤ h.transverse i l u := by
    have hv : h.labels.loc l i < (x.b l).m := h.record.rows.valid hl hlb hlp
    let a : Fin (x.b l).m := ⟨_,hv⟩
    have ha := (h.labels.aligned hl hlb hlp).1
    have hm : family ((x.b l).f a) = h.labels.kind i :=
      (h.record.rows.names l hl a).1.symm.trans ha.symm
    have hr : Range (h.labels.kind i) (h.velocity i l) := by
      rw [← hm]
      have aux (G : FrontHistory) (k i : ℕ) (hi : i < (G.b k).m) :
          G.velocity k i = (G.b k).s ⟨i,hi⟩ := by simp [FrontHistory.velocity,hi]
      unfold velocity
      rw [aux x.G l _ hv]
      exact ((h.rows l hl).legal a).2.2.1
    have he : h.path i l v = h.path i l u + (v-u)*h.velocity i l := x.G.position_eq _ _ _ _
    by_cases heq : h.labels.kind i = 3
    · simp only [transverse,ite_eq_left heq]
      rw [he,hr.2.2.2 heq]; ring
    simp only [transverse,ite_eq_right heq]
    have hne : h.labels.kind i ≠ 2 := by
      intro e
      simp only [Transfers.dir, e, ite_true] at hd
      split at hd <;> norm_num at hd
    have hneg : h.velocity i l ≤ 0 := by
      rcases (show h.labels.kind i = 0 ∨ h.labels.kind i = 1 by omega) with h0|h1
      · exact (hr.1 h0).2.trans (by norm_num)
      exact (hr.2.1 h1).le
    rw [he]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) hneg)
  induction k, hjk using Nat.le_induction generalizing t with
  | base => exact fly j hk hb hp s t hst
  | succ k hle ih =>
    have hl := Nat.le_of_succ_le hk
    have hb' := hb.trans hle
    have hp' := hp.trans_le (h.labels.decreasing i (Nat.le_succ k))
    have hv : h.labels.loc k i < (x.b k).m := h.record.rows.valid hl hb' hp'
    have hf := (h.labels.moves k hk _ (h.labels.retained hk hb' hp)).1
    have he : h.labels.loc (k+1) i = (x.s k).shift (h.labels.loc k i) := by
      simp only [Transfers.loc,site,ite_eq_left hb']; rfl
    have eq : h.path i (k+1) (x.t (k+1)) = h.path i k (x.t (k+1)) := by
      unfold path
      rw [he]
      exact (h.record.rows.matchPos k hk ⟨_,hv⟩ hf).trans (by simp [FrontHistory.position,G,hv])
    have e := ih hl hp' (h.rows k hl).time (hs.trans
      (h.order (show j+1 ≤ x.n+1 by omega) (show k+1 ≤ x.n+1 by omega) (Nat.succ_le_succ hle)))
    have e' := fly (k+1) hk (by omega) hp _ _ ht
    unfold transverse at *
    rw [eq] at e'
    split_ifs at e e' ⊢ <;> exact e'.trans e

def active (i : h.book.Key) (T ν : ℝ) (Z Y : ℝ → ℝ) (t : ℝ) (k : ℕ) : Prop :=
  k ≤ x.n ∧ t ∈ Ioo (x.t k) (x.t (k+1)) ∧ t ∈ Icc 0 T ∧
  h.labels.birth i ≤ k ∧ 0 < h.labels.weight i k ∧ h.labels.dir i = 0 ∧
  |h.path i k t - Z t| ≤ |Y t - Z t| + ν

def visits (T ν : ℝ) (Z Y : ℝ → ℝ) (i : h.book.Key) :=
  {t | ∃ k, h.active i T ν Z Y t k}

def sepVal (T ν : ℝ) (Z Y : ℝ → ℝ) (i : h.book.Key) (t : ℝ) :=
  if ht : t ∈ h.visits T ν Z Y i then
    h.path i (Classical.choose (show ∃ k, h.active i T ν Z Y t k from ht)) t - Z t else 0

theorem visits_measurable (hZ : ContinuousOn Z (Icc 0 T)) (hY : ContinuousOn Y (Icc 0 T))
    (i : h.book.Key) : MeasurableSet (h.visits T ν Z Y i) := by
  unfold visits
  rw [ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  have hp : Continuous (h.path i k) := by
    have e : h.path i k = fun t => h.path i k 0 + (t-0)*h.velocity i k :=
      funext fun t => x.G.position_eq _ _ _ _
    rw [e]; fun_prop
  have hc := ((hp.continuousOn.sub hZ).abs.sub
    ((hY.sub hZ).abs.add (continuousOn_const (c := ν)))).preimage_isClosed_of_isClosed
      isClosed_Icc (isClosed_Iic (a := (0:ℝ)))
  by_cases ha : k ≤ x.n ∧ h.labels.birth i ≤ k ∧ 0 < h.labels.weight i k ∧ h.labels.dir i = 0
  · convert (measurableSet_Ioo (a := x.t k) (b := x.t (k+1))).inter hc.measurableSet using 1
    ext t
    simp [active,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,and_assoc]
  have he : {t | h.active i T ν Z Y t k} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ e =>
      ha ⟨e.1,e.2.2.2.1,e.2.2.2.2.1,e.2.2.2.2.2.1⟩
  rw [he]; exact MeasurableSet.empty


theorem visit_sep (hz : Marker12.Speed T (3/4) (5/4) Z) (i : h.book.Key)
    (s : ℝ) (hs : s ∈ h.visits T ν Z Y i) (t : ℝ) (ht : t ∈ h.visits T ν Z Y i) :
    |s-t| ≤ 2*|h.sepVal T ν Z Y i s - h.sepVal T ν Z Y i t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm,abs_sub_comm (h.sepVal T ν Z Y i s)]
    exact this t ht s hs (le_of_not_ge hst)
  let j := Classical.choose (show ∃ k, h.active i T ν Z Y s k from hs)
  let k := Classical.choose (show ∃ k, h.active i T ν Z Y t k from ht)
  have a : h.active i T ν Z Y s j := Classical.choose_spec hs
  have b : h.active i T ν Z Y t k := Classical.choose_spec ht
  have hjk : j ≤ k := by
    by_contra! he
    exact (not_lt_of_ge hst) ((b.2.1.2.trans_le
      (h.order (show k+1 ≤ x.n+1 from Nat.succ_le_succ b.1)
        (show j ≤ x.n+1 by have := a.1; omega) he)).trans a.2.1.1)
  have e := h.transverse_step i a.2.2.2.2.2.1 a.2.2.2.1 hjk b.1 b.2.2.2.2.1
    a.2.1.2.le b.2.1.1.le hst
  have f := hz s a.2.2.1 t b.2.2.1 hst
  simp only [sepVal,dite_eq_left hs,dite_eq_left ht,abs_of_nonpos (sub_nonpos.mpr hst)]
  change -(s-t) ≤ 2*|h.path i j s - Z s - (h.path i k t - Z t)|
  unfold transverse at e
  split_ifs at e
  · linarith only [e,f.2,hst,neg_le_abs (h.path i j s - Z s - (h.path i k t - Z t))]
  · linarith only [e,f.1,hst,le_abs_self (h.path i j s - Z s - (h.path i k t - Z t))]

open Finset
theorem visit_weight {m : ℕ} (sel : h.Selected m) (hc : 0 ≤ C)
    (hs : 8*C*mass (x.b 0) ≤ 1) :
    ∑ i, h.labels.amount i ≤ mass (x.b 0) + 8*C*StartRow12.acoustic (x.b 0)*mass (x.b 0) := by
  have small : 8*C*h.labels.cohort.initial ≤ 1 := by
    rw [show h.labels.cohort.initial = _ from h.initial]; exact hs
  have b : h.labels.cohort.Budget h.labels.cohort.rank C :=
    Births.budget (G := x.G) h.book h.routing h.record.rows hc
      (by rw [← h.book.initial h.routing]; exact small) (h.cost sel)
  have q := h.labels.new_total b
  have hz : h.labels.cohort.initial = ∑ i with h.labels.birth i = 0, h.labels.amount i := by
    simp [Cohort.initial,Transfers.cohort,Transfers.weight]
  rw [show h.labels.cohort.initial = _ from h.initial,
    show h.labels.mobile = StartRow12.acoustic (x.b 0) from h.mobile] at q
  rw [show h.labels.cohort.initial = _ from h.initial] at hz
  rw [← sum_filter_add_sum_filter_not (s := univ) (fun i => h.labels.birth i = 0)]
  exact add_le_add hz.ge q


theorem visit_bound {m : ℕ} (sel : h.Selected m) (hc : 0 ≤ C)
    (hs : 8*C*mass (x.b 0) ≤ 1) (hD : 0 ≤ D) (hT : T ≤ 2)
    (hsmall : 2*(D+1)*(mass (x.b 0) + 8*C*StartRow12.acoustic (x.b 0)*mass (x.b 0)) ≤ 1/16)
    (hz : Marker12.Speed T (3/4) (5/4) Z)
    (hZ : ContinuousOn Z (Icc 0 T)) (hY : ContinuousOn Y (Icc 0 T)) :
    x.Visits D ν T Z Y := by
  have hd : 0 ≤ 2*(D+1) := by positivity
  refine ⟨h.book.Key,inferInstance,h.sepVal T ν Z Y,h.visits T ν Z Y,
    fun i => 2*(D+1)*h.labels.amount i,fun i => mul_nonneg hd (h.labels.nonneg i),?_,
    h.visits_measurable hZ hY,?_,?_,h.visit_sep hz,?_⟩
  · rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (h.visit_weight sel hc hs) hd).trans hsmall
  · rintro i t ⟨k,hk⟩
    exact hk.2.2.1
  · intro i t ht
    simp only [sepVal,dite_eq_left ht]
    have e := Classical.choose_spec (show ∃ k, h.active i T ν Z Y t k from ht)
    exact e.2.2.2.2.2.2
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  intro k hk hu
  let s : Obs x x.n := ⟨k,t,hk,⟨hu.1.le,hu.2.le⟩,ht.2.trans hT⟩
  unfold localCost load
  rw [h.physical_sum le_rfl s, sum_filter,mul_sum]
  apply sum_le_sum
  intro i _
  have hn : 0 ≤ (h.visits T ν Z Y i).indicator (fun _ => 2*(D+1)*h.labels.amount i) t :=
    Set.indicator_nonneg (fun _ _ => mul_nonneg hd (h.labels.nonneg i)) _
  split
  next hp =>
    by_cases hw : 0 < h.labels.weight i k
    · have hv : t ∈ h.visits T ν Z Y i :=
        ⟨k,hk,hu,ht,hp.1,hw,hp.2.1,hp.2.2⟩
      rw [Set.indicator_of_mem hv]
      exact mul_le_mul_of_nonneg_left (h.labels.decreasing i (Nat.zero_le k)) hd
    exact (mul_nonpos_of_nonneg_of_nonpos hd (le_of_not_gt hw)).trans hn
  next => simpa using hn

end Glass.Walk12.Chain.Base


