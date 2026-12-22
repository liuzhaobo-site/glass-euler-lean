import Loss12
import Budget12
import StartRow12

noncomputable section
namespace Glass.Walk12.Chain
open Finset New12 Initial12 Evolution12 Interaction12 Refine12 StartRow12

def rightAt (b : SlabData) (j : ℕ) := if h : j < b.m then (b.f ⟨j,h⟩).right else 0
def lost (x : Chain) (k j : ℕ) := (1-x.rate k j)*rightAt (x.b k) j
def deficit (x : Chain) (k : ℕ) := |x.lost k (x.s k).k + x.lost k ((x.s k).k+1)|
def product (x : Chain) (k : ℕ) :=
  atSite (x.b k) (x.s k).k * atSite (x.b k) ((x.s k).k+1)

namespace Base
variable {γ δ ε C X : ℝ} {K : Set Point} {B m : ℕ} {x : Chain}
    (h : x.Base γ δ ε C X K B)
include h

theorem single (k : ℕ) (hk : k < x.n) : x.deficit k ≤ 2*C*x.product k := by
  obtain ⟨e⟩ := h.edges k hk
  have hl : (x.s k).k = e.l.val := congrArg Splice.k e.splice_eq
  have hr : (x.s k).k+1 = e.r.val := by rw [hl,← e.hit.1]
  have ha : x.rate k e.l.val = e.e.T.l := by
    rw [e.rates _ e.l.isLt]
    simp [Replace.Portions.rate,splice,Refined.parts]
  have hb : x.rate k e.r.val = e.e.T.r := by
    rw [e.rates _ e.r.isLt]
    simp [Replace.Portions.rate,splice,Refined.parts,e.hit.1]
  unfold deficit lost product
  rw [hr,hl,ha,hb,← mul_assoc]
  simpa [rightAt,atSite,pair,fst,snd] using e.e.T.loss

theorem products (sel : h.Selected m) (hc : 0 ≤ C)
    (hs : 8*C*mass (x.b 0) ≤ 1) (n : ℕ) (hn : n ≤ x.n) :
    (∑ k ∈ range n, x.product k) ≤ 8*acoustic (x.b 0)*mass (x.b 0) := by
  let a := h.book.track h.routing
  let d := a.cohort
  have small : 8*C*d.initial ≤ 1 := by rw [show d.initial = _ from h.initial]; exact hs
  have b : d.Budget d.rank C := Births.budget (G := x.G) h.book h.routing h.record.rows hc
    (by rw [← h.book.initial h.routing]; exact small) (h.cost sel)
  have q := (d.trace.order.prefix_mass d.w d.nonneg hc
    (by rw [d.stock]; exact small) (b.lift_cost d) n hn).2.2
  have he : d.trace.order.moving d.w 0 = a.mobile :=
    d.selected (fun i => a.birth i ≤ 0 ∧ a.kind i ≠ 1)
  rw [he,d.stock,show d.initial = _ from h.initial,show a.mobile = _ from h.mobile] at q
  refine le_trans (le_of_eq ?_) q
  apply sum_congr rfl
  intro k hk
  have ht := (mem_range.mp hk).le.trans hn
  rw [Trace.L,Trace.R,d.row_eq ht,d.row_eq ht,show d.row k = atSite (x.b k) from h.record.rows.read k ht]
  rfl

theorem cumulative (sel : h.Selected m) (hc : 0 ≤ C)
    (hs : 8*C*mass (x.b 0) ≤ 1) (n : ℕ) (hn : n ≤ x.n) :
    (∑ k ∈ range n, x.deficit k) ≤ 16*C*acoustic (x.b 0)*mass (x.b 0) := by
  refine (sum_le_sum fun k hk => h.single k ((mem_range.mp hk).trans_le hn)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (h.products sel hc hs n hn) (by positivity : 0 ≤ 2*C)).trans_eq
    (by ring)
end Base
end Glass.Walk12.Chain


