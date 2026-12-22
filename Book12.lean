import Rank12
import Push12
open Finset
noncomputable section
namespace Glass.New12

/-- A finite array of births. Only strictly positive entries are
allocated cohort identifiers. Coordinates need not start at zero. -/
structure Births (N B : ℕ) where
  first : ℕ → ℕ
  fund : ℕ → ℕ → ℝ
  positive : ∀ k ≤ N, ∀ j, 0 ≤ fund k j
  support : ∀ k ≤ N, ∀ j, 0 < fund k j → j ∈ Set.Ico (first k) (first k + B)

namespace Births
variable {N B : ℕ} (b : Births N B)
def pool := (univ : Finset (Fin (N+1) × Fin B)).filter fun z =>
  0 < b.fund z.1.val (b.first z.1.val + z.2.val)
abbrev Key := ↥b.pool
def time (i : b.Key) := i.val.1.val
def slot (i : b.Key) := b.first (b.time i) + i.val.2.val
def value (i : b.Key) := b.fund (b.time i) (b.slot i)

theorem pos (i : b.Key) : 0 < b.value i := (mem_filter.mp i.property).2

theorem unique {i j : b.Key} (ht : b.time i = b.time j) (hs : b.slot i = b.slot j) : i = j := by
  unfold slot at hs
  rw [ht] at hs
  exact Subtype.ext (Prod.ext (Fin.ext ht) (Fin.ext (Nat.add_left_cancel hs)))
theorem make {k j : ℕ} (hk : k ≤ N) (h : 0 < b.fund k j) :
    ∃ i : b.Key, b.time i = k ∧ b.slot i = j := by
  obtain ⟨hl,hr⟩ := b.support k hk j h
  let z : Fin (N+1) × Fin B := (⟨k,by omega⟩,⟨j-b.first k,by omega⟩)
  have hm : z ∈ b.pool := by
    apply mem_filter.mpr
    exact ⟨mem_univ _,by simpa [z,Nat.add_sub_of_le hl] using h⟩
  exact ⟨⟨z,hm⟩,rfl,Nat.add_sub_of_le hl⟩

theorem read {k : ℕ} (hk : k ≤ N) (j : ℕ) :
    (∑ i : b.Key with b.time i = k ∧ b.slot i = j, b.value i) = b.fund k j := by
  rcases (b.positive k hk j).eq_or_lt with he|hp
  · rw [← he]
    apply sum_eq_zero
    intro i hi
    obtain ⟨a,c⟩ := (mem_filter.mp hi).2
    rw [value,a,c,← he]
  obtain ⟨i,ht,hs⟩ := b.make hk hp
  rw [sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _,ht,hs⟩)]
  · rw [value,ht,hs]
  · intro l hl hn
    obtain ⟨a,c⟩ := (mem_filter.mp hl).2
    exact False.elim (hn (b.unique (a.trans ht.symm) (c.trans hs.symm)))

theorem row {k : ℕ} (hk : k ≤ N) (D : Finset ℕ)
    (cover : ∀ j, 0 < b.fund k j → j ∈ D) :
    (∑ i : b.Key with b.time i = k, b.value i) = ∑ j ∈ D, b.fund k j := by
  simp_rw [← b.read hk,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases hi : b.time i = k
  · have hm := b.pos i
    unfold value at hm
    rw [hi] at hm
    simp [hi,cover _ hm]
  · simp [hi]

/-- The row map is determined before mass labels are allocated. -/
structure Routing (N : ℕ) where
  s : ℕ → Splice
  keep : ℕ → ℕ → ℝ
  fam : ℕ → ℕ → Fin 4
  tag : ℕ → ℕ → Option Bool
  rate : ∀ k < N, ∀ j, keep k j ∈ Set.Icc (0:ℝ) 1
  left : ∀ k < N, fam k (s k).k = (s k).a
  right : ∀ k < N, fam k ((s k).k+1) = (s k).b
  moves : ∀ k < N, ∀ j, 0 < keep k j →
    (s k).fits j ∧ fam (k+1) ((s k).shift j) = fam k j ∧
      tag (k+1) ((s k).shift j) = tag k j

variable (r : Routing N)
def track : Transfers b.Key N where
  s := r.s
  birth := b.time
  start := b.slot
  amount := b.value
  keep := r.keep
  fam := r.fam
  tag := r.tag
  born i := Nat.le_of_lt_succ i.val.1.isLt
  nonneg i := (b.pos i).le
  rate := r.rate
  left := r.left
  right := r.right
  moves := r.moves

theorem fresh {k : ℕ} (hk : k ≤ N) (j : ℕ) :
    (b.track r).fresh k j = b.fund k j := b.read hk j

theorem charge {k : ℕ} (hk : k ≤ N) :
    (∑ i with (b.track r).cohort.birth i = k, (b.track r).cohort.mass i 0) =
      ∑ j ∈ Ico (b.first k) (b.first k + B), b.fund k j :=
  b.row hk _ fun j hp => mem_Ico.mpr (b.support k hk j hp)

theorem initial : (b.track r).cohort.initial =
    ∑ j ∈ Ico (b.first 0) (b.first 0 + B), b.fund 0 j := by
  unfold Cohort.initial
  simp only [Nat.le_zero]
  exact b.charge r (Nat.zero_le N)

open Interaction12 Initial12
variable {G : FrontHistory} {γ δ X C : ℝ} {K : Set Point}

theorem budget (z : Births G.N B) (u : Routing G.N)
    (h : Transfers.Rows G (z.track u) γ δ X K)
    (hc : 0 ≤ C)
    (small : 8*C*(∑ j ∈ Ico (z.first 0) (z.first 0+B), z.fund 0 j) ≤ 1)
    (cost : ∀ k < G.N, (∑ j ∈ Ico (z.first (k+1)) (z.first (k+1)+B), z.fund (k+1) j)
      ≤ C * atSite (G.b k) (u.s k).k * atSite (G.b k) ((u.s k).k+1)) :
    (z.track u).cohort.Budget (z.track u).cohort.rank C := by
  refine ⟨hc,by rw [z.initial]; exact small,(z.track u).cohort.rank_zero,?_,
    (z.track u).cohort.rank_growth⟩
  intro k hk
  rw [z.charge u hk,h.read k hk.le]
  exact cost k hk

theorem cert (z : Births G.N B) (u : Routing G.N)
    (h : Transfers.Rows G (z.track u) γ δ X K)
    {d : ℕ} (hc : (z.track u).Covered d)
    (pair : ∀ k < G.N, (u.s k).k+1 < (G.b k).m) :
    (z.track u).cohort.trace.Cutoff (B*(d+1)) (B*(d+1)) d := by
  apply h.cert hc z.first _ pair
  intro i
  exact z.support _ ((z.track u).born i) _ (z.pos i)

end Births
end Glass.New12
