import Budget12
import Close12
import StartRow12

namespace Glass.Walk12.Chain
open New12 New12.Births Initial12 Interaction12 Evolution12 StartRow12
noncomputable section
variable {γ δ ε C D X M A V e : ℝ} {K : Set Point} {B m : ℕ} {x : Chain}
  {b : SlabData} {v : ℝ} {f : Profile}

def beginAt (b : SlabData) (v : ℝ) : Chain where
  n := 0
  b _ := b
  t i := if i = 0 then 0 else v
  s _ := ⟨0,0,0,0,0,0,le_rfl,Or.inl (by decide),le_rfl,fun _ => rfl⟩
  rate _ _ := 0
  offset _ := 0
  bill _ := atSite b
  flag _ := false

theorem base_start (hs : Start γ δ X K b v) (hb : b.m ≤ B) :
    (beginAt b v).Base γ δ ε C X K B := by
  refine ⟨rfl,?_,hs.fine,?_,fun _ => rfl,?_,?_,?_,?_⟩
  · intro j hj
    change pos b 0 j ∈ _
    rw [pos,dite_eq_left (show j < b.m from hj)]
    exact hs.window _
  · intro j hp
    change 0 < atSite b j at hp
    change fam b j ≠ 3
    unfold atSite at hp
    split at hp
    next hj => rw [fam,dite_eq_left hj]; exact hs.physical _
    next => exact (lt_irrefl _ hp).elim
  · intro _ _ j
    change 0 ≤ atSite b j
    unfold atSite
    split
    · exact (hs.legal _).2.2.2.le
    · exact le_rfl
  · intro _ _ j hp
    change 0 < atSite b j at hp
    unfold atSite at hp
    split at hp
    next hj => exact ⟨Nat.zero_le _,by simpa [beginAt] using hj.trans_le hb⟩
    next => exact (lt_irrefl _ hp).elim
  · intro k hk
    have he : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    exact ⟨hs.time.le,hs.stop,hs.legal,hs.tails,hs.faces,hs.binary,hs.meet⟩
  · intro k hk
    exact (Nat.not_lt_zero k hk).elim

theorem terminate (hs : Start γ δ X K b v) (hb : b.m ≤ B)
    (hd : 0 < δ)
    (step : ∀ (x : Chain) (h : x.Base γ δ ε C X K B), x.b 0 = b → h.Selected m →
      x.t (x.n+1) < 8 → ∃ (y : Add x) (v : y.Valid γ δ ε C K B), (v.base h).Selected m) :
    ∃ (x : Chain) (h : x.Base γ δ ε C X K B), x.b 0 = b ∧ h.Selected m ∧
      x.t (x.n+1) = 8 := by
  by_contra bad
  have grow (n : ℕ) : ∃ (x : Chain) (h : x.Base γ δ ε C X K B),
      x.b 0 = b ∧ h.Selected m ∧ x.n = n := by
    induction n with
    | zero =>
      exact ⟨_,base_start hs hb,rfl,fun k hk => (Nat.not_lt_zero k hk).elim,rfl⟩
    | succ n ih =>
      obtain ⟨y,h,he,hsel,hny⟩ := ih
      have ht : y.t (y.n+1) < 8 :=
        lt_of_le_of_ne (h.rows _ le_rfl).stop (fun h₁ => bad ⟨y,h,he,hsel,h₁⟩)
      obtain ⟨a,ha,hv⟩ := step y h he hsel ht
      exact ⟨a.seq,ha.base h,by simp [Add.seq,he],hv,congrArg Nat.succ hny⟩
  let J := B*(m+1+1)
  let L := (MeetingOrder.markerBound J J (m+1))^2
  obtain ⟨x,h,he,hsel,hn⟩ := grow (L+1)
  have H : x.n ≤ L :=
    (h.book.track h.routing).cohort.trace.count (h.record.finite (h.policy hsel hd))
  exact (Nat.not_succ_le_self L) (by omega)

theorem resolve (H : Box γ D ε K) (hK : IsCompact K) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
    ∀ {δ X M A V e v : ℝ} {b : SlabData} {f : Profile} (m : ℕ),
    0 < δ → Start γ δ X K b v → 8*C*mass b ≤ 1 → 2*mass b ≤ ρ →
    2*mass b ≤ M → 4*acoustic b ≤ A → (D+1+C)*(2*mass b) ≤ V →
    l1 X (slabProfile γ b 0) f ≤ e →
    Resolved γ X δ M 2 A V D K m f e := by
  obtain ⟨ρ,C,hr,hC,go⟩ := prolong H hK
  refine ⟨ρ,C,hr,hC,?_⟩
  intro δ X M A V e v b f m hd hs hsmall hρ hM hA hV he
  let B := max b.m (2*cap ε (δ/4)+2)
  have step (x : Chain) (h : x.Base γ δ ε C X K B) (eq : x.b 0 = b)
      (sel : h.Selected m) (ht : x.t (x.n+1) < 8) :
      ∃ (y : Add x) (w : y.Valid γ δ ε C K B), (w.base h).Selected m := by
    exact go h sel hd (le_max_right _ _) (by rw [h.initial,eq]; exact hsmall)
      (by rw [h.initial,eq]; exact hρ) ht
  obtain ⟨x,h,eq,sel,hend⟩ := terminate hs (le_max_left _ _) hd step
  have hi : (h.book.track h.routing).cohort.initial = mass b := h.initial.trans (congrArg mass eq)
  have ha : (h.book.track h.routing).mobile = acoustic b :=
    h.mobile.trans (congrArg acoustic eq)
  obtain ⟨w,hw,_,_⟩ := h.record.trial (h.policy sel hd) hC.le
    (by rw [← h.book.initial h.routing,hi]; exact hsmall) (h.cost sel)
    (M := M) (A := A) (D := D) (V := V) (f := f) (e := e)
    (by erw [hi]; exact hM) (by erw [ha]; exact hA) (by erw [hi]; exact hV)
    (by change l1 X (slabProfile γ (x.b 0) 0) f ≤ e; rw [eq]; exact he)
  exact ⟨w.G,w.α,w.fi,w.de,w.C,w.r,by rw [hw]; exact hend,w.init,w.approx⟩

end
end Glass.Walk12.Chain

