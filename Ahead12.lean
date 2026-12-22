import MainWave12
import Forward12

open Finset
noncomputable section
namespace Glass.New12.Transfers
variable {ι : Type} [Fintype ι] {N : ℕ} (a : Transfers ι N)

theorem ordered {i j : ι} {n : ℕ} (hn : n ≤ N)
    (hi : a.birth i = 0) (hj : a.birth j = 0)
    (pi : 0 < a.weight i n) (pj : 0 < a.weight j n)
    (he : a.kind i = a.kind j) (hl : a.start i ≤ a.start j) : a.loc n i ≤ a.loc n j := by
  obtain ⟨u,hu⟩ := a.cohort.death_after (i := i) hn pi
  obtain ⟨v,hv⟩ := a.cohort.death_after (i := j) hn pj
  have h := Forward12.same_family_order a.cohort.trace.order
    (i := (i,u)) (j := (j,v)) (Nat.zero_le n) hn hi.le hj.le hu hv he hl
  exact (a.cohort.pos (i,u) n).symm.le.trans (h.trans (a.cohort.pos (j,v) n).le)


theorem region (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ l ∈ a.sites n with P l, a.cohort.row n l) =
    ∑ i with a.birth i ≤ n ∧ P (a.loc n i), a.weight i n := by
  have h := a.distribution n (fun l => if P l then 1 else 0)
  simpa [sum_filter,ite_mul,ite_and] using h
end Glass.New12.Transfers


namespace Glass.Walk12.Chain.Base
open New12 Initial12 Interaction12 Evolution12 StartRow12
variable {γ δ ε C X : ℝ} {K : Set Point} {B m : ℕ} {x : Chain}
    (h : x.Base γ δ ε C X K B)

theorem selected_mass (n : ℕ) (hn : n ≤ x.n) (P : ℕ → Prop) [DecidablePred P] :
    (∑ j : Fin (x.b n).m with P j.val, size ((x.b n).f j)) =
    ∑ i with h.labels.birth i ≤ n ∧ P (h.labels.loc n i), h.labels.weight i n := by
  have he : (∑ j : Fin (x.b n).m with P j.val, size ((x.b n).f j)) =
      ∑ j ∈ range (x.b n).m, if P j then atSite (x.b n) j else 0 := by
    rw [sum_filter,← Fin.sum_univ_eq_sum_range (fun j => if P j then atSite (x.b n) j else 0)]
    simp [atSite]
  rw [he,← h.labels.region n P,show h.labels.cohort.row n = atSite (x.b n) from h.record.rows.read n hn,
    sum_filter]
  apply sum_subset
  · intro j hj
    obtain ⟨i,hi⟩ := h.record.rows.occupied n hn j (mem_range.mp hj)
    exact mem_image.mpr ⟨i,mem_univ _,hi.2.2⟩
  intro j _ hj
  simp [atSite,show ¬j < (x.b n).m from fun he => hj (mem_range.mpr he)]

theorem outside (sel : h.Selected m) (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1)
    (n : ℕ) (hn : n ≤ x.n) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (lift : ∀ i, h.labels.birth i = 0 → 0 < h.labels.weight i n → P (h.labels.loc n i) →
      Q (h.labels.start i)) :
    (∑ j : Fin (x.b n).m with P j.val, size ((x.b n).f j)) ≤
    (∑ j : Fin (x.b 0).m with Q j.val, size ((x.b 0).f j)) +
      8*C*acoustic (x.b 0)*mass (x.b 0) := by
  have small : 8*C*h.labels.cohort.initial ≤ 1 := by
    rw [show h.labels.cohort.initial = _ from h.initial]; exact hs
  have b : h.labels.cohort.Budget h.labels.cohort.rank C :=
    Births.budget (G := x.G) h.book h.routing h.record.rows hc
      (by rw [← h.book.initial h.routing]; exact small) (h.cost sel)
  have q := h.labels.new_total b
  rw [show h.labels.cohort.initial = _ from h.initial,
    show h.labels.mobile = acoustic (x.b 0) from h.mobile] at q
  rw [h.selected_mass n hn P,h.selected_mass 0 (Nat.zero_le _) Q]
  refine le_trans ?_ (add_le_add le_rfl q)
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hw : h.labels.weight i n ≤ h.labels.weight i 0 := h.labels.decreasing i (Nat.zero_le _)
  have nn := h.labels.nn i n
  have hy := h.labels.nn i 0
  have hz : h.labels.weight i 0 = h.labels.amount i := rfl
  have he : h.labels.loc 0 i = h.labels.start i := rfl
  rw [he]
  by_cases hb : h.labels.birth i = 0
  · simp only [hb,Nat.zero_le,true_and,ne_eq,not_true_eq_false,ite_false,add_zero]
    by_cases hp : P (h.labels.loc n i)
    · rcases nn.eq_or_lt with hl|hl
      · rw [← hl]; split_ifs <;> linarith
      simpa [hp,lift i hb hl hp] using hw
    simp [hp]; split <;> linarith
  simp only [ite_eq_left hb]
  split_ifs <;> linarith

theorem ahead (sel : h.Selected m) (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1)
    (n : ℕ) (hn : n ≤ x.n) (j : Fin (x.b 0).m)
    (hj : family ((x.b 0).f j) = 2) (hp : 0 < h.labels.weight (h.key j) n) :
    (∑ l : Fin (x.b n).m with h.labels.loc n (h.key j) < l.val, size ((x.b n).f l)) ≤
    (∑ l : Fin (x.b 0).m with j.val < l.val ∨ fam (x.b 0) l.val ≠ 2, size ((x.b 0).f l)) +
      8*C*acoustic (x.b 0)*mass (x.b 0) := by
  apply h.outside sel hc hs n hn (fun l => h.labels.loc n (h.key j) < l)
    (fun l => j.val < l ∨ fam (x.b 0) l ≠ 2)
  intro i hi hu hl
  by_contra! he
  have ha : h.labels.kind i = 2 := by
    unfold Transfers.kind
    rw [hi]
    exact he.2
  obtain ⟨hb,hk⟩ := h.key_data j
  have ht : h.labels.kind (h.key j) = 2 := by
    unfold Transfers.kind
    rw [hb,hk]
    change fam (x.b 0) j.val = 2
    simp [fam,hj]
  exact hl.not_ge (h.labels.ordered hn hi hb hu hp (ha.trans ht.symm) (he.1.trans_eq hk.symm))
end Glass.Walk12.Chain.Base

