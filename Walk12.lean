import Dispatch12
import Prefix12
import Respeed12

namespace Glass.Walk12
noncomputable section
open New12 New12.Births Initial12 Interaction12 Evolution12 Refine12 Respeed12 Thin12
def fam (b : SlabData) (j : ℕ) : Fin 4 := if h : j < b.m then family (b.f ⟨j,h⟩) else 0
def mark (b : SlabData) (j : ℕ) := if h : j < b.m then shock (b.f ⟨j,h⟩) else none
def pos (b : SlabData) (t : ℝ) (j : ℕ) := if h : j < b.m then slabPos b t ⟨j,h⟩ else 0

structure Row (γ δ : ℝ) (K : Set Point) (b : SlabData) (t v : ℝ) : Prop where
  time : t ≤ v
  stop : v ≤ 8
  legal : RowOK γ δ K b
  tails : b.p 0 = base γ ∧ b.p b.m = b.p 0
  faces : Monotone (slabPos b t) ∧ Monotone (slabPos b v)
  binary : Binary b v
  meet : v < 8 → ∃ i j, Incident b v i j

structure Edge (γ δ ε C : ℝ) (K : Set Point) (b c : SlabData) (v : ℝ)
    (s : Splice) (keep fund : ℕ → ℝ) (flag : Bool) where
  l : Fin b.m
  r : Fin b.m
  hit : Incident b v l r
  ok : RowOK γ δ K b
  e : Refined γ δ ε C K flag hit ok
  splice_eq : s = splice hit ok e.U.F
  rates : ∀ j < b.m, keep j = e.parts.rate j
  bill : ∀ j, fund j = e.parts.born j
  labels : ∀ j : Fin (splice hit ok e.U.F).w, fam c (l.val+j.val) = family (e.d.localFront j)
  smallL : C*size (b.f l) < 1
  smallR : C*size (b.f r) < 1/2
  next : atSite c = atSite e.d.row
  pay : ∀ j, keep j ∈ Set.Icc (0:ℝ) 1
  left : fam b s.k = s.a
  right : fam b (s.k+1) = s.b
  moves : ∀ j, 0 < keep j → s.fits j ∧ fam c (s.shift j) = fam b j ∧ mark c (s.shift j) = mark b j
  profile : slabProfile γ b v = slabProfile γ c v
  fits : ∀ j : Fin b.m, s.fits j.val → pos c v (s.shift j.val) = slabPos b v j
  follow : Follows δ C b c s keep

structure Chain where
  n : ℕ
  t : ℕ → ℝ
  b : ℕ → SlabData
  s : ℕ → Splice
  rate : ℕ → ℕ → ℝ
  offset : ℕ → ℕ
  bill : ℕ → ℕ → ℝ
  flag : ℕ → Bool

namespace Chain
variable (x : Chain)
def G : FrontHistory := ⟨x.n,x.t,x.b⟩

structure Base (γ δ ε C X : ℝ) (K : Set Point) (B : ℕ) : Prop where
  start : x.t 0 = 0
  window : ∀ j < (x.b 0).m, pos (x.b 0) (x.t 0) j ∈ Set.Icc 0 X
  fine : Quarter δ (x.b 0)
  physical : ∀ j, 0 < x.bill 0 j → fam (x.b 0) j ≠ 3
  first : ∀ j, atSite (x.b 0) j = x.bill 0 j
  nn : ∀ k ≤ x.n, ∀ j, 0 ≤ x.bill k j
  supp : ∀ k ≤ x.n, ∀ j, 0 < x.bill k j → j ∈ Set.Ico (x.offset k) (x.offset k+B)
  rows : ∀ k ≤ x.n, Row γ δ K (x.b k) (x.t k) (x.t (k+1))
  edges : ∀ k < x.n, Nonempty (Edge γ δ ε C K (x.b k) (x.b (k+1)) (x.t (k+1))
    (x.s k) (x.rate k) (x.bill (k+1)) (x.flag k))

namespace Base
variable {γ δ ε C X : ℝ} {K : Set Point} {B : ℕ} {x : Chain}
    (h : x.Base γ δ ε C X K B)

def book : Births x.n B := ⟨x.offset,x.bill,h.nn,h.supp⟩
def routing : Routing x.n where
  s := x.s
  keep := x.rate
  fam k := fam (x.b k)
  tag k := mark (x.b k)
  rate k hk := (Classical.choice (h.edges k hk)).pay
  left k hk := (Classical.choice (h.edges k hk)).left
  right k hk := (Classical.choice (h.edges k hk)).right
  moves k hk := (Classical.choice (h.edges k hk)).moves

def Selected (m : ℕ) := ∀ k < x.n, x.flag k = true ↔ m ≤ orderAt (G := x.G) h.book h.routing k

include h in
theorem order : MonotoneOn x.t (Set.Iic (x.n+1)) := by
  intro i _ j hj hij
  change j ≤ x.n+1 at hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (h.rows k (by omega)).time

theorem record : Record (G := x.G) h.book h.routing γ δ X K := by
  refine ⟨h.first,?_,?_,fun k hk => (h.rows k hk).legal,h.order,h.start,
    (h.rows _ le_rfl).stop,fun k hk => (h.rows k hk).faces,?_,?_,h.window,
    fun k hk => (h.rows k hk).tails⟩
  · intro k hk
    obtain ⟨e⟩ := h.edges k hk
    have hd : ∀ s : Splice, s = splice e.hit e.ok e.e.U.F →
        ∃ d : Replace (x.b k) (x.t (k+1)) s, ∃ p : Replace.Portions d,
        (∀ j < (x.b k).m, x.rate k j = p.rate j) ∧
        (∀ j, x.bill (k+1) j = p.born j) ∧ atSite (x.b (k+1)) = atSite d.row := by
      rintro _ rfl
      exact ⟨e.e.d,e.e.parts,e.rates,e.bill,e.next⟩
    obtain ⟨d,p,hd₁,hd₂,hd₃⟩ := hd _ e.splice_eq
    exact ⟨⟨d,p,hd₁,hd₂,hd₃⟩⟩
  · intro k hk j
    have hv : j.val < (x.b k).m := j.isLt
    simp [routing,fam,mark,G,hv]
    exact ⟨rfl,rfl⟩
  · exact fun k hk => (Classical.choice (h.edges k hk)).profile
  · exact fun k hk => (Classical.choice (h.edges k hk)).fits

variable {m : ℕ}
theorem result (sel : h.Selected m) (k : ℕ) (hk : k < x.n) :
    Nonempty (ResultAt x.G h.book h.routing m γ δ ε C K k) := by
  obtain ⟨e⟩ := h.edges k hk
  exact ⟨⟨e.l,e.r,e.hit,e.ok,x.flag k,sel k hk,e.e,e.splice_eq,e.rates,
    e.bill,e.labels,e.smallL,e.smallR⟩⟩

theorem policy (sel : h.Selected m) (hd : 0 < δ) : Policy x.G h.book h.routing m :=
  dispatch h.record hd h.physical (h.result sel)

theorem cost (sel : h.Selected m) (k : ℕ) (hk : k < x.n) :
    (∑ j ∈ Finset.Ico (x.offset (k+1)) (x.offset (k+1)+B), x.bill (k+1) j) ≤
    C * atSite (x.b k) (x.s k).k * atSite (x.b k) ((x.s k).k+1) :=
  (Classical.choice (h.result sel k hk)).bill_le _

include h in
theorem follow (k : ℕ) (hk : k < x.n) :
    Follows δ C (x.b k) (x.b (k+1)) (x.s k) (x.rate k) :=
  (Classical.choice (h.edges k hk)).follow

end Base
end Chain
end
end Glass.Walk12


