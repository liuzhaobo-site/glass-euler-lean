import Transfer12
import Interaction12

namespace Glass.New12.Transfers
open Evolution12 Initial12 Interaction12 Finset Set
variable {ι : Type} [Fintype ι] {G : FrontHistory}
variable {γ δ C X : ℝ} {K : Set Point} {m : ℕ}
variable (a : Transfers ι G.N)

/-- Data visible on the actual Euler rows. The recurrence is checked
one output site at a time, without choosing individual mass labels. -/
structure Rows (G : FrontHistory) (a : Transfers ι G.N) (γ δ X : ℝ) (K : Set Point) : Prop where
  first : ∀ j, atSite (G.b 0) j = a.fresh 0 j
  step : ∀ k < G.N, ∀ j, atSite (G.b (k+1)) j =
    a.push k j (atSite (G.b k)) + a.fresh (k+1) j
  names : ∀ k ≤ G.N, ∀ j : Fin (G.b k).m,
    a.fam k j.val = family ((G.b k).f j) ∧ a.tag k j.val = shock ((G.b k).f j)
  legal : ∀ k ≤ G.N, RowOK γ δ K (G.b k)
  time : MonotoneOn G.t (Set.Iic (G.N+1))
  start : G.t 0 = 0
  stop : G.t (G.N+1) ≤ 8
  faces : ∀ k ≤ G.N, Monotone (slabPos (G.b k) (G.t k)) ∧
    Monotone (slabPos (G.b k) (G.t (k+1)))
  matchRow : ∀ k < G.N, slabProfile γ (G.b k) (G.t (k+1)) =
    slabProfile γ (G.b (k+1)) (G.t (k+1))
  matchPos : ∀ k < G.N, ∀ j : Fin (G.b k).m, (a.s k).fits j.val →
    G.position (k+1) (G.t (k+1)) ((a.s k).shift j.val) = slabPos (G.b k) (G.t (k+1)) j
  window : ∀ j < (G.b 0).m, G.position 0 (G.t 0) j ∈ Set.Icc 0 X
  tails : ∀ k ≤ G.N, (G.b k).p 0 = base γ ∧ (G.b k).p (G.b k).m = (G.b k).p 0

variable {a} (h : Rows G a γ δ X K)
include h

theorem Rows.read (k : ℕ) (hk : k ≤ G.N) :
    a.cohort.row k = atSite (G.b k) :=
  a.recover (fun k => atSite (G.b k)) h.first h.step k hk

theorem Rows.valid {i : ι} {k : ℕ} (hk : k ≤ G.N) (hb : a.birth i ≤ k)
    (hw : 0 < a.weight i k) : a.loc k i < (G.b k).m := by
  have pos : 0 < a.cohort.row k (a.loc k i) := by
    apply lt_of_lt_of_le hw
    unfold Cohort.row
    apply single_le_sum (f := fun j => a.weight j k) (a := i)
    · exact fun x _ => a.nn x k
    · exact mem_filter.mpr ⟨mem_univ _,hb,rfl⟩
  rw [h.read k hk] at pos
  by_contra hn
  simp [atSite,hn] at pos

variable [DecidableEq ι]

noncomputable def Rows.run {g : ι → ℕ} (b : a.cohort.Budget g C)
    (cut : ∀ i, a.kind i = 3 → m+1 ≤ g i) :
    Run G (Cohort.Label ι G.N) γ X δ C 2 K m where
  tr := a.cohort.trace
  w := a.cohort.w
  gen x := g x.1
  tag x := a.sign x.1
  nonneg := a.cohort.nonneg
  coeff := b.coeff
  small := by rw [a.cohort.stock]; exact b.small
  born x := a.born x.1
  zero x := b.zero x.1
  cutoff x := cut x.1
  growth := b.lift_growth a.cohort
  cost := b.lift_cost a.cohort
  valid k hk x hb hd := by
    change site a.cohort.trace.s a.cohort.trace.birth a.cohort.trace.start k x < _
    rw [show site a.cohort.trace.s a.cohort.trace.birth a.cohort.trace.start k x =
      a.loc k x.1 from a.cohort.pos x k]
    exact h.valid hk hb (a.cohort.alive hd)
  aligned k hk j x hb hd he := by
    have eq : a.loc k x.1 = j.val := (a.cohort.pos x k).symm.trans he
    have ha := a.aligned hk hb (a.cohort.alive hd)
    rw [eq] at ha
    exact ⟨ha.1.trans (h.names k hk j).1,ha.2.trans (h.names k hk j).2⟩
  exactSize k hk j := by
    rw [a.cohort.row_eq hk,h.read k hk]
    simp [atSite]
  time := h.time
  start := h.start
  stop := h.stop
  faces := h.faces
  matchRow := h.matchRow
  matchPos := h.matchPos
  window x hb hd := h.window _ (h.valid (Nat.zero_le _) hb.le (a.cohort.alive hd))
  accuracy k hk j := (h.legal k hk j).1
  tails := h.tails
  speed k hk j := (h.legal k hk j).2.1

end Glass.New12.Transfers
namespace Glass.New12.Transfers
open Evolution12 Initial12 Interaction12
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : FrontHistory}
variable {γ δ C X : ℝ} {K : Set Point} {m : ℕ}
variable {a : Transfers ι G.N} (h : Rows G a γ δ X K) {g : ι → ℕ}
variable (b : a.cohort.Budget g C) (cut : ∀ i, a.kind i = 3 → m+1 ≤ g i)

noncomputable def mobile {N : ℕ} (a : Transfers ι N) := ∑ i with a.birth i ≤ 0 ∧ a.kind i ≠ 1, a.amount i

theorem Rows.totals :
    (h.run b cut).total = 2*a.cohort.initial ∧
    (h.run b cut).tr.order.moving (h.run b cut).w 0 = a.mobile := by
  exact ⟨congrArg (fun z : ℝ => 2*z) a.cohort.stock,
    a.cohort.selected (fun i => a.birth i ≤ 0 ∧ a.kind i ≠ 1)⟩

noncomputable def Rows.trial {D A V M e : ℝ} {f : Profile}
    (cap : 2*a.cohort.initial ≤ M)
    (ac : 4*a.mobile ≤ A)
    (var : (D+1+C)*(2*a.cohort.initial) ≤ V)
    (err : l1 X (slabProfile γ (G.b 0) 0) f ≤ e) :
    Trial γ X δ M 2 A V D K m f e :=
  ⟨G,Cohort.Label ι G.N,C,h.run b cut,by
    unfold Run.Initial
    rw [(h.totals b cut).1,(h.totals b cut).2]
    exact ⟨cap,ac,var⟩,err⟩

end Glass.New12.Transfers

