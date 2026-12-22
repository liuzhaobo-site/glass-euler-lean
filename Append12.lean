import Walk12

namespace Glass.Walk12.Chain
open New12 New12.Births Initial12 Interaction12 Evolution12 Refine12 Respeed12 Thin12
noncomputable section
variable {γ δ ε C X : ℝ} {K : Set Point} {B m : ℕ} {x : Chain}

structure Add (x : Chain) where
  t : ℝ
  b : SlabData
  s : Splice
  pay : ℕ → ℝ
  off : ℕ
  bill : ℕ → ℝ
  flag : Bool

namespace Add
variable (y : Add x)
def seq : Chain where
  n := x.n+1
  t j := if j = x.n+2 then y.t else x.t j
  b j := if j = x.n+1 then y.b else x.b j
  s j := if j = x.n then y.s else x.s j
  rate j := if j = x.n then y.pay else x.rate j
  offset j := if j = x.n+1 then y.off else x.offset j
  bill j := if j = x.n+1 then y.bill else x.bill j
  flag j := if j = x.n then y.flag else x.flag j

structure Valid (γ δ ε C : ℝ) (K : Set Point) (B : ℕ) : Prop where
  row : Walk12.Row γ δ K y.b (x.t (x.n+1)) y.t
  nn : ∀ j, 0 ≤ y.bill j
  supp : ∀ j, 0 < y.bill j → j ∈ Set.Ico y.off (y.off+B)
  edge : Nonempty (Edge γ δ ε C K (x.b x.n) y.b (x.t (x.n+1)) y.s y.pay y.bill y.flag)

variable {y} (v : y.Valid γ δ ε C K B) (h : x.Base γ δ ε C X K B)
include h v

theorem Valid.base : y.seq.Base γ δ ε C X K B := by
  refine ⟨by simp [seq,h.start],?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [seq] using h.window
  · simpa [seq] using h.fine
  · simpa [seq] using h.physical
  · simpa [seq] using h.first
  · intro k hk
    change k ≤ x.n+1 at hk
    by_cases he : k = x.n+1
    · simpa [seq,he] using v.nn
    · simpa [seq,he] using h.nn k (by omega)
  · intro k hk
    change k ≤ x.n+1 at hk
    by_cases he : k = x.n+1
    · simpa [seq,he] using v.supp
    · simpa [seq,he] using h.supp k (by omega)
  · intro k hk
    change k ≤ x.n+1 at hk
    by_cases he : k = x.n+1
    · simpa [seq,he] using v.row
    · simpa [seq,he,show k ≠ x.n+2 by omega] using h.rows k (by omega)
  · intro k hk
    change k < x.n+1 at hk
    by_cases he : k = x.n
    · simpa [seq,he] using v.edge
    · simpa [seq,he,show k ≠ x.n+1 by omega] using h.edges k (by omega)

theorem Valid.extendsOld :
    Transfers.Extend (h.book.track h.routing)
      ((v.base h).book.track (v.base h).routing) := by
  apply extendTrack (G := x.G) (G' := y.seq.G)
  · exact Nat.le_succ _
  · intro k hk
    change k < x.n at hk
    exact (ite_eq_right hk.ne).symm
  · intro k hk
    change k < x.n at hk
    exact (ite_eq_right hk.ne).symm
  · intro k hk
    change k ≤ x.n at hk
    exact (ite_eq_right (show k ≠ x.n+1 by omega)).symm

omit v h in
def nextOrder (h : x.Base γ δ ε C X K B) (i : ℕ) :=
  let c := (h.book.track h.routing).cohort
  max (c.lowest (c.level x.n) x.n i) (c.lowest (c.level x.n) x.n (i+1))

theorem Valid.selected (old : h.Selected m)
    (pick : y.flag = true ↔ m ≤ nextOrder h y.s.k) : (v.base h).Selected m := by
  intro k hk
  have ext := v.extendsOld h
  change k < x.n+1 at hk
  by_cases he : k = x.n
  · subst k
    have hl := ext.same.equal x.n le_rfl
    change (if x.n = x.n then y.flag else x.flag x.n) = true ↔ _
    rw [ite_eq_left rfl]
    let c := ((v.base h).book.track (v.base h).routing).cohort
    have hs : (v.base h).routing.s x.n = y.s := by simp [Base.routing,seq]
    unfold orderAt
    dsimp only
    rw [hs]
    erw [← hl y.s.k,← hl (y.s.k+1)]
    exact pick
  · have hk' : k < x.n := by omega
    change (if k = x.n then y.flag else x.flag k) = true ↔ _
    rw [ite_eq_right he,← stable_order (G := x.G) (G' := y.seq.G)
      (z := h.book) (u := h.routing) (z' := (v.base h).book) (u' := (v.base h).routing) ext k hk']
    exact old k hk'

end Add
end
end Glass.Walk12.Chain

