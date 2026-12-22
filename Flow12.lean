import Compress12

noncomputable section
namespace Glass.New12
open Finset
/-- Each cohort is born at one site. Its remaining mass is extended
constantly before birth and by zero after the final row. -/
structure Cohort (ι : Type) (N : ℕ) where
  s : ℕ → Splice
  birth : ι → ℕ
  start : ι → ℕ
  family : ι → Fin 4
  mass : ι → ℕ → ℝ
  born : ∀ i, birth i ≤ N
  anti : ∀ i, Antitone (mass i)
  before : ∀ i k, k ≤ birth i → mass i k = mass i 0
  last : ∀ i, mass i (N+1) = 0
  left : ∀ n < N, ∀ i, birth i ≤ n → 0 < mass i n →
    site s birth start n i = (s n).k → family i = (s n).a
  right : ∀ n < N, ∀ i, birth i ≤ n → 0 < mass i n →
    site s birth start n i = (s n).k+1 → family i = (s n).b
  valid : ∀ n < N, ∀ i, birth i ≤ n → 0 < mass i (n+1) →
    (s n).fits (site s birth start n i)

namespace Cohort
variable {ι : Type} {N : ℕ} (h : Cohort ι N)
abbrev Label (ι : Type) (N : ℕ) := ι × Fin (N+1)
def w (x : Label ι N) := h.mass x.1 x.2.val - h.mass x.1 (x.2.val+1)
def death (x : Label ι N) := if 0 < h.w x then x.2.val+1 else 0
theorem nonneg (x : Label ι N) : 0 ≤ h.w x :=
  sub_nonneg.mpr (h.anti x.1 (Nat.le_succ _))

theorem alive {x : Label ι N} {k : ℕ} (hx : k < h.death x) :
    0 < h.mass x.1 k := by
  unfold death at hx
  split at hx
  next hp =>
    have hz := h.anti x.1 (show x.2.val+1 ≤ N+1 by omega)
    rw [h.last] at hz
    exact lt_of_lt_of_le (hz.trans_lt (sub_pos.mp hp)) (h.anti _ (by omega))
  next => omega

theorem pos (x : Label ι N) (k : ℕ) :
    site h.s (fun x : Label ι N => h.birth x.1) (fun x => h.start x.1) k x =
      site h.s h.birth h.start k x.1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [site,ih]

def trace : Trace (Label ι N) N where
  s := h.s
  birth x := h.birth x.1
  start x := h.start x.1
  death := h.death
  family x := h.family x.1
  left k hk x hb hd hs := h.left k hk _ hb (h.alive hd) ((h.pos x k).symm.trans hs)
  right k hk x hb hd hs := h.right k hk _ hb (h.alive hd) ((h.pos x k).symm.trans hs)
  valid k hk x hb hd := by rw [h.pos]; exact h.valid k hk _ hb (h.alive hd)

theorem tail (i : ι) {k : ℕ} (hk : k ≤ N) :
    (∑ q : Fin (N+1), if k < h.death (i,q) then h.w (i,q) else 0) = h.mass i k := by
  let a (n : ℕ) := h.mass i (max k n)
  calc
    _ = ∑ q : Fin (N+1), (a q.val - a (q.val+1)) := by
      apply sum_congr rfl
      intro q _
      by_cases he : k ≤ q.val
      · simp only [a,max_eq_right he,max_eq_right (he.trans (Nat.le_succ _)),death]
        split
        next hp => rw [ite_eq_left (show k < q.val+1 by omega)]; rfl
        next hp =>
          rw [ite_eq_right (Nat.not_lt_zero _)]
          exact le_antisymm (h.nonneg (i,q)) (not_lt.mp hp)
      · simp only [a,max_eq_left (le_of_not_ge he),max_eq_left (show q.val+1 ≤ k by omega),
          sub_self,death]
        split <;> split <;> first | rfl | omega
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun n => a n - a (n+1)),sum_range_sub']
      simp [a,max_eq_right (show k ≤ N+1 by omega),h.last]

end Cohort
end Glass.New12
namespace Glass.New12.Cohort
open Finset
variable {ι : Type} {N : ℕ} (h : Cohort ι N)

theorem total (i : ι) : (∑ q : Fin (N+1), h.w (i,q)) = h.mass i 0 := by
  rw [← h.tail i (Nat.zero_le N)]
  apply sum_congr rfl
  intro q _
  by_cases he : 0 < h.w (i,q)
  · simp [death,he]
  · have hz := le_antisymm (not_lt.mp he) (h.nonneg (i,q))
    simp [hz]

variable [Fintype ι]
theorem selected (P : ι → Prop) [DecidablePred P] :
    (∑ x : Label ι N with P x.1, h.w x) = ∑ i with P i, h.mass i 0 := by
  rw [sum_filter,Fintype.sum_prod_type,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hp : P i <;> simp [hp,h.total]

def row (k j : ℕ) := ∑ i with h.birth i ≤ k ∧ site h.s h.birth h.start k i = j, h.mass i k

theorem row_eq {k : ℕ} (hk : k ≤ N) (j : ℕ) :
    (∑ x ∈ occupants h.trace.s h.trace.birth h.trace.death h.trace.start k j, h.w x) =
      h.row k j := by
  rw [occupants,sum_filter,Fintype.sum_prod_type,row,sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [trace,h.pos]
  by_cases hb : h.birth i ≤ k
  · by_cases hs : site h.s h.birth h.start k i = j
    · simpa [hb,hs] using h.tail i hk
    · simp [hs]
  · simp [hb]

end Glass.New12.Cohort

namespace Glass.New12.Cohort
open Finset
variable {ι : Type} {N : ℕ} [Fintype ι] [DecidableEq ι] (h : Cohort ι N)

def initial := ∑ i with h.birth i ≤ 0, h.mass i 0

def Present (k j : ℕ) (i : ι) := h.birth i ≤ k ∧ 0 < h.mass i k ∧ site h.s h.birth h.start k i = j

omit [DecidableEq ι] in
theorem present {k j : ℕ} {x : Label ι N}
    (hx : x ∈ occupants h.trace.s h.trace.birth h.trace.death h.trace.start k j) :
    h.Present k j x.1 := by
  obtain ⟨hb,hd,hs⟩ := (mem_filter.mp hx).2
  exact ⟨hb,h.alive hd,(h.pos x k).symm.trans hs⟩

structure Budget (g : ι → ℕ) (C : ℝ) : Prop where
  coeff : 0 ≤ C
  small : 8*C*h.initial ≤ 1
  zero : ∀ i, h.birth i = 0 → g i = 0
  cost : ∀ k < N, (∑ i with h.birth i = k+1, h.mass i 0) ≤
    C * h.row k (h.s k).k * h.row k ((h.s k).k+1)
  growth : ∀ k < N, ∀ i, h.birth i = k+1 → ∀ l, h.Present k (h.s k).k l →
    ∀ r, h.Present k ((h.s k).k+1) r → g i ≤ max (g l) (g r) + 1

variable {g : ι → ℕ} {C : ℝ}

omit [DecidableEq ι] in
theorem stock : h.trace.order.stock h.w 0 = h.initial :=
  h.selected (fun i => h.birth i ≤ 0)

omit [DecidableEq ι] in
theorem Budget.lift_cost (b : h.Budget g C) (k : ℕ) (hk : k < N) :
    (∑ x with h.trace.birth x = k+1, h.w x) ≤
      C * (∑ x ∈ h.trace.L k, h.w x) * (∑ x ∈ h.trace.R k, h.w x) := by
  rw [Trace.L,Trace.R,h.row_eq hk.le,h.row_eq hk.le]
  exact (h.selected (fun i => h.birth i = k+1)).trans_le (b.cost k hk)

omit [DecidableEq ι] in
theorem Budget.lift_growth (b : h.Budget g C) (k : ℕ) (hk : k < N)
    (x : Label ι N) (hx : h.trace.birth x = k+1)
    (l : Label ι N) (hl : l ∈ h.trace.L k) (r : Label ι N) (hr : r ∈ h.trace.R k) :
    g x.1 ≤ max (g l.1) (g r.1) + 1 :=
  b.growth k hk _ hx _ (h.present hl) _ (h.present hr)

theorem Budget.decay (b : h.Budget g C) (d : ℕ) :
    (∑ i with d ≤ g i, h.mass i 0) ≤ (1/2:ℝ)^d * (2*h.initial) := by
  have small := b.small
  rw [← h.stock] at small
  have e := (h.trace.order.cutoff_mass h.w (fun x => g x.1) h.nonneg b.coeff small
    (fun x => h.born x.1) (fun x => b.zero x.1) (b.lift_cost h) (b.lift_growth h)).2 d
  rw [h.stock,h.selected (fun i => d ≤ g i)] at e
  exact e

end Glass.New12.Cohort
namespace Glass.New12.Cohort
open Finset
variable {ι : Type} {N : ℕ} (h : Cohort ι N)

theorem death_after {i : ι} {k : ℕ} (hk : k ≤ N) (hm : 0 < h.mass i k) :
    ∃ q : Fin (N+1), k < h.death (i,q) := by
  by_contra! he
  rw [← h.tail i hk] at hm
  simp [fun q => Nat.not_lt.mpr (he q)] at hm

variable [Fintype ι]

theorem witness {i : ι} {k j : ℕ} (hk : k ≤ N) (hp : h.Present k j i) :
    ∃ x ∈ occupants h.trace.s h.trace.birth h.trace.death h.trace.start k j, x.1 = i := by
  obtain ⟨q,hq⟩ := h.death_after hk hp.2.1
  exact ⟨(i,q),mem_filter.mpr ⟨mem_univ _,hp.1,hq,(h.pos (i,q) k).trans hp.2.2⟩,rfl⟩

variable [DecidableEq ι]

theorem cutoff (g : ι → ℕ) (d B : ℕ) (offset : ℕ → ℕ)
    (slots : ∀ i, g i ≤ d → h.start i ∈ Set.Ico (offset (h.birth i)) (offset (h.birth i)+B))
    (parents : ∀ k < N, ∀ i, h.birth i = k+1 → g i ≤ d →
      (∃ l, h.Present k (h.s k).k l ∧ g l < g i) ∧
      (∃ j, h.Present k ((h.s k).k+1) j ∧ g j < g i))
    (active : ∀ k < N, (∃ l, h.Present k (h.s k).k l ∧ g l ≤ d) ∧
      (∃ j, h.Present k ((h.s k).k+1) j ∧ g j ≤ d)) :
    h.trace.Cutoff (B*(d+1)) (B*(d+1)) d := by
  refine h.trace.cutoff_of_sites (fun x => g x.1) d B offset
    (fun x => slots x.1) (fun x => h.born x.1) ?_ ?_
  · intro k hk x hx hd
    obtain ⟨⟨l,pl,gl⟩,⟨r,pr,gr⟩⟩ := parents k hk x.1 hx hd
    obtain ⟨a,ha,ea⟩ := h.witness hk.le pl
    obtain ⟨b,hb,eb⟩ := h.witness hk.le pr
    exact ⟨⟨a,ha,ea.symm ▸ gl⟩,b,hb,eb.symm ▸ gr⟩
  · intro k hk
    obtain ⟨⟨l,pl,gl⟩,⟨r,pr,gr⟩⟩ := active k hk
    obtain ⟨a,ha,ea⟩ := h.witness hk.le pl
    obtain ⟨b,hb,eb⟩ := h.witness hk.le pr
    exact ⟨⟨a,ha,ea.symm ▸ gl⟩,b,hb,eb.symm ▸ gr⟩

end Glass.New12.Cohort

