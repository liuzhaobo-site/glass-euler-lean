import Flow12

noncomputable section
namespace Glass.New12
open Finset

/-- Local data on a finite history. A single coefficient at a site
acts on all mass still at the site. Birth amounts are never modified. -/
structure Transfers (ι : Type) (N : ℕ) where
  s : ℕ → Splice
  birth : ι → ℕ
  start : ι → ℕ
  amount : ι → ℝ
  keep : ℕ → ℕ → ℝ
  fam : ℕ → ℕ → Fin 4
  tag : ℕ → ℕ → Option Bool
  born : ∀ i, birth i ≤ N
  nonneg : ∀ i, 0 ≤ amount i
  rate : ∀ k < N, ∀ j, keep k j ∈ Set.Icc (0:ℝ) 1
  left : ∀ k < N, fam k (s k).k = (s k).a
  right : ∀ k < N, fam k ((s k).k+1) = (s k).b
  moves : ∀ k < N, ∀ j, 0 < keep k j →
    (s k).fits j ∧ fam (k+1) ((s k).shift j) = fam k j ∧
      tag (k+1) ((s k).shift j) = tag k j

namespace Transfers
variable {ι : Type} {N : ℕ} (a : Transfers ι N)

def loc := site a.s a.birth a.start
def weight (i : ι) : ℕ → ℝ
  | 0 => a.amount i
  | k+1 => if k < N then
    if a.birth i ≤ k then a.keep k (a.loc k i) * weight i k else weight i k
    else 0

theorem nn (i : ι) (k : ℕ) : 0 ≤ a.weight i k := by
  induction k with
  | zero => exact a.nonneg i
  | succ k ih =>
    rw [weight]
    split
    next hk =>
      split
      · exact mul_nonneg (a.rate k hk _).1 ih
      · exact ih
    · exact le_rfl

theorem decreasing (i : ι) : Antitone (a.weight i) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [weight]
  split
  next hk =>
    split
    · exact mul_le_of_le_one_left (a.nn i k) (a.rate k hk _).2
    · exact le_rfl
  · exact a.nn i k

theorem unpaid (i : ι) {k : ℕ} (hb : k ≤ a.birth i) : a.weight i k = a.amount i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : k < N := hb.trans (a.born i)
    rw [weight,ite_eq_left hk,ite_eq_right (by omega),ih (by omega)]

theorem retained {i : ι} {k : ℕ} (hk : k < N) (hb : a.birth i ≤ k)
    (hp : 0 < a.weight i (k+1)) : 0 < a.keep k (a.loc k i) := by
  rw [weight,ite_eq_left hk,ite_eq_left hb] at hp
  exact pos_of_mul_pos_left hp (a.nn i k)

def kind (i : ι) := a.fam (a.birth i) (a.start i)
def sign (i : ι) := a.tag (a.birth i) (a.start i)

theorem aligned {i : ι} {k : ℕ} (hk : k ≤ N) (hb : a.birth i ≤ k)
    (hp : 0 < a.weight i k) :
    a.kind i = a.fam k (a.loc k i) ∧ a.sign i = a.tag k (a.loc k i) := by
  induction k, hb using Nat.le_induction with
  | base => simp [kind,sign,loc,site_birth]
  | succ k hb ih =>
    have h := a.moves k hk _ (a.retained hk hb hp)
    have hloc : a.loc (k+1) i = (a.s k).shift (a.loc k i) := by
      simp only [loc,site,ite_eq_left hb]
    rw [hloc,h.2.1,h.2.2]
    exact ih (by omega) (hp.trans_le (a.decreasing i (Nat.le_succ _)))

def cohort : Cohort ι N where
  s := a.s
  birth := a.birth
  start := a.start
  family := a.kind
  mass := a.weight
  born := a.born
  anti := a.decreasing
  before i _ hb := a.unpaid i hb
  last i := by simp [weight]
  left k hk i hb hp e := by
    rw [(a.aligned hk.le hb hp).1,show a.loc k i = _ from e,a.left k hk]
  right k hk i hb hp e := by
    rw [(a.aligned hk.le hb hp).1,show a.loc k i = _ from e,a.right k hk]
  valid k hk i hb hp := (a.moves k hk _ (a.retained hk hb hp)).1

end Transfers
end Glass.New12
namespace Glass.New12.Transfers
open Finset
variable {ι : Type} {N : ℕ} [Fintype ι] (a : Transfers ι N)

def fresh (k j : ℕ) := ∑ i with a.birth i = k ∧ a.start i = j, a.amount i
def sites (k : ℕ) := univ.image (a.loc k)
def push (k j : ℕ) (m : ℕ → ℝ) :=
  ∑ l ∈ a.sites k, if (a.s k).shift l = j then a.keep k l * m l else 0

theorem distribution (k : ℕ) (f : ℕ → ℝ) :
    (∑ l ∈ a.sites k, f l * a.cohort.row k l) =
      ∑ i, if a.birth i ≤ k then f (a.loc k i) * a.weight i k else 0 := by
  simp only [Cohort.row,sum_filter,mul_sum]
  simp only [cohort]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  erw [sum_eq_single_of_mem (a.loc k i) (mem_image_of_mem _ (mem_univ _))]
  · simp [loc,mul_ite]
  · intro l _ hl
    simp [show site a.s a.birth a.start k i ≠ l from Ne.symm hl]

theorem pushed (k j : ℕ) :
    a.push k j (a.cohort.row k) =
      ∑ i, if a.birth i ≤ k ∧ (a.s k).shift (a.loc k i) = j then
        a.keep k (a.loc k i) * a.weight i k else 0 := by
  have e := a.distribution k (fun l => if (a.s k).shift l = j then a.keep k l else 0)
  simpa only [push,ite_mul,zero_mul,ite_and] using e
theorem recurrence {k : ℕ} (hk : k < N) (j : ℕ) :
    a.cohort.row (k+1) j = a.push k j (a.cohort.row k) + a.fresh (k+1) j := by
  rw [a.pushed]
  simp only [Cohort.row,fresh,sum_filter,← sum_add_distrib]
  simp only [cohort]
  apply sum_congr rfl
  intro i _
  by_cases hb : a.birth i ≤ k
  · simp [loc,site,weight,hk,hb,show a.birth i ≤ k+1 by omega,show a.birth i ≠ k+1 by omega]
  · rw [a.unpaid i (by omega)]
    simp [site,hb,show a.birth i ≤ k+1 ↔ a.birth i = k+1 by omega]

theorem recover (m : ℕ → ℕ → ℝ)
    (first : ∀ j, m 0 j = a.fresh 0 j)
    (step : ∀ k < N, ∀ j, m (k+1) j = a.push k j (m k) + a.fresh (k+1) j)
    (k : ℕ) (hk : k ≤ N) : a.cohort.row k = m k := by
  induction k with
  | zero =>
    funext j
    rw [first]
    simp [Cohort.row,cohort,fresh,site,weight]
  | succ k ih =>
    funext j
    rw [a.recurrence hk,step k hk,ih (by omega)]

end Glass.New12.Transfers

