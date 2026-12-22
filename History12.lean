import Book12

namespace Glass.New12.Births
open Finset Interaction12 Initial12 Evolution12
noncomputable section
variable {G : FrontHistory} {γ δ X C : ℝ} {K : Set Point} {B m : ℕ}
  (z : Births G.N B) (u : Routing G.N)

/-- A local update is allowed to reselect the speeds in the next row.
Its front masses and the two inherited fractions are fixed. -/
structure Step (k : ℕ) where
  rep : Replace (G.b k) (G.t (k+1)) (u.s k)
  p : Replace.Portions rep
  rate : ∀ i < (G.b k).m, u.keep k i = p.rate i
  funds : ∀ j, z.fund (k+1) j = p.born j
  next : atSite (G.b (k+1)) = atSite rep.row

structure Record (γ δ X : ℝ) (K : Set Point) : Prop where
  first : ∀ j, atSite (G.b 0) j = z.fund 0 j
  step : ∀ k < G.N, Nonempty (Step (G := G) z u k)
  names : ∀ k ≤ G.N, ∀ j : Fin (G.b k).m,
    u.fam k j.val = family ((G.b k).f j) ∧ u.tag k j.val = shock ((G.b k).f j)
  legal : ∀ k ≤ G.N, RowOK γ δ K (G.b k)
  time : MonotoneOn G.t (Set.Iic (G.N+1))
  start : G.t 0 = 0
  stop : G.t (G.N+1) ≤ 8
  faces : ∀ k ≤ G.N, Monotone (slabPos (G.b k) (G.t k)) ∧
    Monotone (slabPos (G.b k) (G.t (k+1)))
  matchRow : ∀ k < G.N, slabProfile γ (G.b k) (G.t (k+1)) =
    slabProfile γ (G.b (k+1)) (G.t (k+1))
  matchPos : ∀ k < G.N, ∀ j : Fin (G.b k).m, (u.s k).fits j.val →
    G.position (k+1) (G.t (k+1)) ((u.s k).shift j.val) = slabPos (G.b k) (G.t (k+1)) j
  window : ∀ j < (G.b 0).m, G.position 0 (G.t 0) j ∈ Set.Icc 0 X
  tails : ∀ k ≤ G.N, (G.b k).p 0 = base γ ∧ (G.b k).p (G.b k).m = (G.b k).p 0

variable {z u} (h : Record (G := G) z u γ δ X K)

theorem Step.read {k : ℕ} (s : Step (G := G) z u k) (hk : k < G.N)
    (hD : range (G.b k).m ⊆ (z.track u).sites k) (j : ℕ) :
    atSite (G.b (k+1)) j =
      (z.track u).push k j (atSite (G.b k)) + (z.track u).fresh (k+1) j := by
  rw [s.next,s.p.balance _ hD,z.fresh u hk,s.funds]
  apply congrArg (· + s.p.born j)
  unfold Replace.Portions.push Transfers.push
  apply sum_congr rfl
  intro i _
  by_cases hv : i < (G.b k).m
  · rw [← s.rate i hv]; rfl
  · simp [atSite,hv]

include h
theorem Record.first_eq : (z.track u).cohort.row 0 = atSite (G.b 0) := by
  funext j
  rw [h.first,← z.fresh u (Nat.zero_le _)]
  simp [Cohort.row,Transfers.cohort,Transfers.fresh,site,Transfers.weight]

theorem Record.support {k : ℕ} (hk : k ≤ G.N)
    (he : (z.track u).cohort.row k = atSite (G.b k)) :
    range (G.b k).m ⊆ (z.track u).sites k := by
  intro j hj
  have hl := mem_range.mp hj
  have hp : 0 < (z.track u).cohort.row k j := by
    rw [he,atSite,dite_eq_left hl]
    exact (h.legal k hk ⟨j,hl⟩).2.2.2
  by_contra hn
  apply hp.not_ge
  unfold Cohort.row
  apply sum_nonpos
  intro i hi
  exact False.elim (hn (mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2.2⟩))

theorem Record.read (k : ℕ) (hk : k ≤ G.N) :
    (z.track u).cohort.row k = atSite (G.b k) := by
  induction k with
  | zero => exact h.first_eq
  | succ k ih =>
    have prev := ih (by omega)
    obtain ⟨s⟩ := h.step k hk
    funext j
    rw [(z.track u).recurrence hk,prev,s.read hk (h.support (by omega) prev)]

theorem Record.rows : Transfers.Rows G (z.track u) γ δ X K := by
  refine ⟨fun j => (h.first j).trans (z.fresh u (Nat.zero_le _) j).symm,?_,h.names,
    h.legal,h.time,h.start,h.stop,h.faces,h.matchRow,h.matchPos,h.window,h.tails⟩
  intro k hk j
  obtain ⟨s⟩ := h.step k hk
  exact s.read hk (h.support hk.le (h.read k hk.le)) j

theorem Record.pair (k : ℕ) (hk : k < G.N) : (u.s k).k+1 < (G.b k).m := by
  obtain ⟨s⟩ := h.step k hk
  exact s.rep.room
end
end Glass.New12.Births


namespace Glass.New12.Births
open Finset Interaction12 Initial12 Evolution12
variable {G : FrontHistory} {γ δ X C : ℝ} {K : Set Point} {B m : ℕ}
  {z : Births G.N B} {u : Routing G.N}
  (h : Record (G := G) z u γ δ X K)

/-- A new site at the terminal generation is permitted. At later
generations a positive correction must join a surviving front. -/
noncomputable def orderAt (z : Births G.N B) (u : Routing G.N) (k : ℕ) :=
  let c := (z.track u).cohort
  max (c.lowest (c.level k) k (u.s k).k) (c.lowest (c.level k) k ((u.s k).k+1))

structure Policy (G : FrontHistory) (z : Births G.N B) (u : Routing G.N) (m : ℕ) : Prop where
  initial : ∀ j, 0 < z.fund 0 j → u.fam 0 j ≠ 3
  aux : ∀ k < G.N, ∀ j, 0 < z.fund (k+1) j → u.fam (k+1) j = 3 →
    m ≤ orderAt (G := G) z u k
  high : ∀ k < G.N, m < orderAt (G := G) z u k →
    ∀ j, 0 < z.fund (k+1) j → ∃ l < (G.b k).m, 0 < u.keep k l ∧ (u.s k).shift l = j

theorem Policy.cut (p : Policy G z u m) (i : z.Key) (hi : (z.track u).kind i = 3) :
    m+1 ≤ (z.track u).cohort.rank i := by
  have hv := z.pos i
  unfold value at hv
  change u.fam (z.time i) (z.slot i) = 3 at hi
  cases e : z.time i with
  | zero =>
    rw [e] at hi hv
    exact False.elim (p.initial _ hv hi)
  | succ k =>
    rw [e] at hi hv
    have hk : k < G.N := by have hv : z.time i ≤ G.N := (z.track u).born i; omega
    rw [(z.track u).cohort.rank_eq hk e]
    exact Nat.succ_le_succ (p.aux k hk _ hv hi)

include h
theorem Record.covered (p : Policy G z u m) : (z.track u).Covered (m+1) := by
  intro k hk i hi hp
  by_cases ho : orderAt (G := G) z u k ≤ m
  · left
    obtain ⟨ha,hb⟩ := max_le_iff.mp ho
    exact ⟨Nat.lt_succ_of_le ha,Nat.lt_succ_of_le hb⟩
  change z.time i = k+1 at hi
  change 0 < z.fund (z.time i) (z.slot i) at hp
  rw [hi] at hp
  obtain ⟨l,hl,hr,hs⟩ := p.high k hk (lt_of_not_ge ho) _ hp
  obtain ⟨a,ha⟩ := h.rows.occupied k hk.le l hl
  have he : (z.track u).loc k a = l := ha.2.2
  right
  refine ⟨a,?_⟩
  rw [he]
  exact ⟨ha,hr,hs⟩

theorem Record.finite (p : Policy G z u m) :
    (z.track u).cohort.trace.Cutoff (B*(m+1+1)) (B*(m+1+1)) (m+1) :=
  z.cert u h.rows (h.covered p) h.pair

end Glass.New12.Births

namespace Glass.New12.Births
open Finset Interaction12 Initial12 Evolution12
variable {G : FrontHistory} {γ δ X C : ℝ} {K : Set Point} {B m : ℕ}
  {z : Births G.N B} {u : Routing G.N}

attribute [local instance] Trial.fi Trial.de
theorem Record.trial (h : Record (G := G) z u γ δ X K) (p : Policy G z u m)
    {A V D M e : ℝ} {f : Profile}
    (hc : 0 ≤ C)
    (small : 8*C*(∑ j ∈ Ico (z.first 0) (z.first 0+B), z.fund 0 j) ≤ 1)
    (cost : ∀ k < G.N, (∑ j ∈ Ico (z.first (k+1)) (z.first (k+1)+B), z.fund (k+1) j)
      ≤ C * atSite (G.b k) (u.s k).k * atSite (G.b k) ((u.s k).k+1))
    (cap : 2*(z.track u).cohort.initial ≤ M)
    (ac : 4*(z.track u).mobile ≤ A)
    (var : (D+1+C)*(2*(z.track u).cohort.initial) ≤ V)
    (err : l1 X (slabProfile γ (G.b 0) 0) f ≤ e) :
    ∃ v : Trial γ X δ M 2 A V D K m f e, v.G = G ∧ v.C = C ∧
      v.r.tr.Cutoff (B*(m+1+1)) (B*(m+1+1)) (m+1) := by
  have b := z.budget u h.rows hc small cost
  exact ⟨h.rows.trial b p.cut cap ac var err,rfl,rfl,h.finite p⟩

end Glass.New12.Births

