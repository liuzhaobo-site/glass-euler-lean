import Acc12
import Drop12

noncomputable section
open Finset
namespace Glass.New12.Transfers
open Interaction12 Walk12 Walk12.Chain Initial12 Evolution12
variable {ι : Type} [Fintype ι] {G : FrontHistory} {γ δ X : ℝ} {K : Set Point}
  {a : Transfers ι G.N} (r : Rows G a γ δ X K)
include r
theorem Rows.loss_site {k : ℕ} (hk : k < G.N) (j : ℕ) (hj : j < (G.b k).m) :
    (∑ i with a.birth i ≤ k ∧ a.loc k i = j, a.dir i * a.drop k i) =
    (1-a.keep k j)*rightAt (G.b k) j := by
  let f := (G.b k).f ⟨j,hj⟩
  have hm : a.cohort.row k j = size f := by rw [r.read k hk.le]; simp [atSite,hj,f]
  have hr : rightAt (G.b k) j = orientation f * size f := by simp [rightAt,hj,signed,f]
  rw [hr,← hm,← mul_assoc,Cohort.row,mul_sum]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hb,hl⟩ := (mem_filter.mp hi).2
  change _ = _ * a.weight i k
  unfold drop
  rw [weight,ite_eq_left hk,ite_eq_left hb,hl]
  rcases (a.nn i k).eq_or_lt with hn|hn
  · simp [← hn]
  obtain ⟨h₁,h₂⟩ := a.aligned hk.le hb hn
  rw [hl] at h₁ h₂
  obtain ⟨h₃,h₄⟩ := r.names k hk.le ⟨j,hj⟩
  have he : a.dir i = orientation f := by
    unfold dir orientation
    rw [h₁.trans h₃,h₂.trans h₄]
  rw [he]
  ring
end Glass.New12.Transfers

namespace Glass.Walk12.Chain.Base
open Initial12 Evolution12 Interaction12 New12 Refine12
variable {γ δ ε C X : ℝ} {K : Set Point} {B m : ℕ} {x : Chain}
    (h : x.Base γ δ ε C X K B)
abbrev labels := h.book.track h.routing

theorem paid {k : ℕ} (hk : k < x.n) (i : h.book.Key) (hi : 0 < h.labels.drop k i) :
    h.labels.birth i ≤ k ∧ 0 < h.labels.weight i k ∧
    (h.labels.loc k i = (x.s k).k ∨ h.labels.loc k i = (x.s k).k+1) := by
  have hp : 0 < h.labels.weight i k :=
    lt_of_le_of_lt (h.labels.nn i (k+1)) (sub_pos.mp hi)
  have hb : h.labels.birth i ≤ k := by
    by_contra hn
    have hl := Nat.lt_of_not_ge hn
    rw [Transfers.drop,h.labels.unpaid i hl.le,h.labels.unpaid i hl] at hi
    exact (lt_irrefl _) (sub_pos.mp hi)
  refine ⟨hb,hp,?_⟩
  let j := h.labels.loc k i
  have hj : j < (x.b k).m := h.record.rows.valid hk.le hb hp
  obtain ⟨e⟩ := h.edges k hk
  have hl : (x.s k).k = e.l.val := congrArg Splice.k e.splice_eq
  by_contra! hn
  have ht : h.labels.keep k j = 1 := by
    change x.rate k j = 1
    rw [e.rates j hj]
    rw [hl] at hn
    simp [Replace.Portions.rate,splice,j,hn]
  rw [Transfers.drop,Transfers.weight,ite_eq_left hk,ite_eq_left hb,ht,one_mul] at hi
  exact (lt_irrefl _) (sub_pos.mp hi)

theorem exact_deficit {k : ℕ} (hk : k < x.n) :
    |∑ i, h.labels.dir i * h.labels.drop k i| = x.deficit k := by
  have hr : (x.s k).k+1 < (x.b k).m := h.record.pair k hk
  have site (j) (hj : j < (x.b k).m) :
      (∑ i with h.labels.birth i ≤ k ∧ h.labels.loc k i = j, h.labels.dir i * h.labels.drop k i)
      = x.lost k j := h.record.rows.loss_site hk j hj
  rw [deficit,← site _ hr,← site _ (Nat.lt_of_succ_lt hr),sum_filter,sum_filter,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rcases (h.labels.drop_nn k i).eq_or_lt with h₀|h₀
  · simp [← h₀]
  obtain ⟨hb,_,hl|hl⟩ := h.paid hk i h₀ <;> simp [hb,hl]

theorem survive (sel : h.Selected m) (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1)
    (P R : h.book.Key → Prop) [DecidablePred P] [DecidablePred R]
    (hp : ∀ i, P i → h.labels.dir i = -1) (n : ℕ) (hn : n ≤ x.n)
    (sep : ∀ k < n, ∀ i, P i → 0 < h.labels.drop k i → ∀ j, R j → h.labels.drop k j = 0) :
    (∑ i with P i, (h.labels.amount i - h.labels.weight i n)) ≤
    16*C*StartRow12.acoustic (x.b 0)*mass (x.b 0) +
    ∑ i with h.labels.dir i = 1 ∧ ¬R i, h.labels.amount i := by
  refine (h.labels.protect P R hp n sep).trans (add_le_add ?_ le_rfl)
  exact (sum_congr rfl fun k hk => h.exact_deficit ((mem_range.mp hk).trans_le hn)).trans_le
    (h.cumulative sel hc hs n hn)
end Glass.Walk12.Chain.Base


