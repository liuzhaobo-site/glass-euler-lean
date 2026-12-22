import Cone12

noncomputable section
open Finset
namespace Glass.New12.Transfers
variable {ι : Type} [Fintype ι] {N : ℕ} (a : Transfers ι N)
theorem new_total [DecidableEq ι] {C : ℝ} {g : ι → ℕ} (b : a.cohort.Budget g C) :
    (∑ i with a.birth i ≠ 0, a.amount i) ≤ 8*C*a.mobile*a.cohort.initial := by
  let d := a.cohort
  have q := (d.trace.order.prefix_mass d.w d.nonneg b.coeff
    (by rw [d.stock]; exact b.small) (b.lift_cost d) N le_rfl).1
  have he : d.trace.order.moving d.w 0 = a.mobile :=
    d.selected (fun i => a.birth i ≤ 0 ∧ a.kind i ≠ 1)
  have hf : d.trace.order.stock d.w N = ∑ i, a.amount i := by
    refine (d.selected (fun i => a.birth i ≤ N)).trans ?_
    simp [a.born,d,cohort,weight]
  rw [he,hf,d.stock] at q
  have hz : d.initial = ∑ i with a.birth i = 0, a.amount i := by
    simp [Cohort.initial,d,cohort,weight]
  refine le_trans (le_of_eq ?_) q
  rw [hz,eq_sub_iff_add_eq,add_comm]
  exact sum_filter_add_sum_filter_not _ _ _
end Glass.New12.Transfers

namespace Glass.Walk12.Chain.Base
open New12 Initial12 Evolution12 Interaction12
variable {γ δ ε C X : ℝ} {K : Set Point} {B m : ℕ} {x : Chain}
    (h : x.Base γ δ ε C X K B)
theorem rest (sel : h.Selected m) (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1)
    (R : h.book.Key → Prop) [DecidablePred R] :
    (∑ i with h.labels.dir i = 1 ∧ ¬R i, h.labels.amount i) ≤
    8*C*StartRow12.acoustic (x.b 0)*mass (x.b 0) +
    ∑ i with h.labels.birth i = 0 ∧ h.labels.dir i = 1 ∧ ¬R i, h.labels.amount i := by
  have small : 8*C*h.labels.cohort.initial ≤ 1 := by
    rw [show h.labels.cohort.initial = _ from h.initial]; exact hs
  have b : h.labels.cohort.Budget h.labels.cohort.rank C :=
    Births.budget (G := x.G) h.book h.routing h.record.rows hc
      (by rw [← h.book.initial h.routing]; exact small) (h.cost sel)
  have q := h.labels.new_total b
  rw [show h.labels.cohort.initial = _ from h.initial,
    show h.labels.mobile = StartRow12.acoustic (x.b 0) from h.mobile] at q
  refine le_trans ?_ (add_le_add q le_rfl)
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hp := h.labels.nonneg i
  by_cases he : h.labels.birth i = 0
  · simp [he]
  simp [he]
  split <;> first | exact hp | exact le_rfl



theorem protected_mass (sel : h.Selected m) (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1)
    {n : ℕ} (hn : n ≤ x.n) (ht : x.t n ≤ 2)
    (P R : h.book.Key → Prop) [DecidablePred P] [DecidablePred R]
    (hp : ∀ i, P i → h.labels.birth i = 0 ∧ h.labels.dir i = -1)
    (hr : ∀ i, R i → h.labels.birth i = 0 ∧ h.labels.kind i = 2)
    (gap : ∀ i, P i → ∀ j, R j → h.path j 0 0 + 1 < h.path i 0 0) :
    (∑ i with P i, h.labels.amount i) - (∑ i with P i, h.labels.weight i n) ≤
    24*C*StartRow12.acoustic (x.b 0)*mass (x.b 0) +
    ∑ i with h.labels.birth i = 0 ∧ h.labels.dir i = 1 ∧ ¬R i, h.labels.amount i := by
  rw [← sum_sub_distrib]
  refine (h.train_survival sel hc hs hn ht P R hp hr gap).trans ?_
  exact (add_le_add le_rfl (h.rest sel hc hs R)).trans_eq (by ring)
end Glass.Walk12.Chain.Base
