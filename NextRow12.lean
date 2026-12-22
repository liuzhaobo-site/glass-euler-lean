import Thin12
import Respeed12

/-! A single actual update supplies the next slab including its right
face. A simultaneous pair elsewhere gives a zero-length slab. Otherwise
we aim beyond the deadline and truncate the flight so that even the
terminal face has only binary unresolved sites. -/
noncomputable section
open Set
namespace Glass.NextRow12
open New12 Initial12 Interaction12 Evolution12 Refine12 Respeed12 Thin12
variable {γ δ ε D C t T r : ℝ} {K : Set Point} {b c : SlabData} {σ : Splice}

/-- A rate acts only at an actual input index. -/
def Carries (b c : SlabData) (s : Splice) (rate : ℕ → ℝ) :=
  ∀ i : Fin b.m, 0 < rate i.val → s.fits i.val ∧
    ∃ j : Fin c.m, j.val = s.shift i.val ∧
      family (c.f j) = family (b.f i) ∧ shock (c.f j) = shock (b.f i)

theorem carries_of_slots (d : Replace b t σ) (p : Replace.Portions d)
    (slots : ∀ i : Fin b.m, (i.val = σ.k ∨ i.val = σ.k+1) → 0 < p.rate i.val →
      ∃ j : Fin σ.w, σ.k+j.val = σ.shift i.val ∧
        family (d.localFront j) = family (b.f i) ∧ shock (d.localFront j) = shock (b.f i)) :
    Carries b d.row σ p.rate := by
  intro i hp
  have hf := p.within hp
  refine ⟨hf,?_⟩
  obtain ⟨j,hj,_⟩ := d.shift_pos i hf
  refine ⟨j,hj,?_⟩
  have hr := d.room
  by_cases hmid : i.val = σ.k ∨ i.val = σ.k+1
  · obtain ⟨l,he,hl⟩ := slots i hmid hp
    have hn : ¬j.val < σ.k := by omega
    have hb : j.val < σ.k+σ.w := by omega
    have eq : d.row.f j = d.localFront l := by
      change d.front' j = _
      unfold Replace.front'
      rw [dite_eq_right hn,dite_eq_left hb]
      exact congrArg d.localFront (Fin.ext (by dsimp; omega))
    rwa [eq]
  have eq : d.row.f j = b.f i := by
    change d.front' j = _
    unfold Replace.front'
    unfold Splice.shift at hj
    by_cases hx : i.val < σ.k
    · rw [ite_eq_left hx] at hj
      rw [dite_eq_left (show j.val < σ.k by omega)]
      exact congrArg b.f (Fin.ext hj)
    rw [ite_eq_right hx,ite_eq_right (not_or.mp hmid).1,ite_eq_right (not_or.mp hmid).2] at hj
    rw [dite_eq_right (show ¬j.val < σ.k by omega),
      dite_eq_right (show ¬j.val < σ.k+σ.w by omega)]
    exact congrArg b.f (Fin.ext (by dsimp; omega))
  rw [eq]
  exact ⟨rfl,rfl⟩

theorem binary_strict (h : StrictMono (slabPos b t)) : Binary b t := by
  rintro z _ i j hij hi hj
  exact ((h hij).ne (hi.trans hj.symm)).elim

theorem truncate {η : ℝ} {v : Fin b.m → ℝ} (ht : t < T)
    (h : Flight γ δ η K b t (T+1) v r) :
    ∃ τ, t < τ ∧ τ ≤ T ∧ Monotone (slabPos (restart b t v) τ) ∧
      Binary (restart b t v) τ ∧ (τ < T → ∃ i j, Incident (restart b t v) τ i j) ∧
      (∀ x ∈ Ioo t τ, StrictMono (slabPos (restart b t v) x)) := by
  rcases le_or_gt r T with hr|hr
  · have hs := h.stop.resolve_left (by linarith)
    exact ⟨r,h.duration,hr,h.finish,binary_stop hs,fun _ => hs.2.1,h.clear⟩
  have hs := h.clear T ⟨ht,hr⟩
  exact ⟨T,ht,le_rfl,hs.monotone,binary_strict hs,fun hn => (lt_irrefl _ hn).elim,
    fun x hx => h.clear x ⟨hx.1,hx.2.trans hr⟩⟩

end Glass.NextRow12

namespace Glass.Refine12.Refined
open New12 Initial12 Interaction12 Evolution12 Respeed12 Thin12 NextRow12
variable {γ δ ε D C t T r : ℝ} {K : Set Point} {b c : SlabData} {u w : Fin b.m}
  {hi : Incident b t u w} {h : RowOK γ δ K b} {simple : Bool}
  (e : Refined γ δ ε C K simple hi h)

theorem carries : Carries b e.d.row (splice hi h e.U.F) e.parts.rate := by
  apply carries_of_slots
  intro i hmid hp
  let s := splice hi h e.U.F
  have hl : u.val = s.k := rfl
  have hr : w.val = s.k+1 := hi.1
  rcases hmid with he|he
  · have hiu : i = u := Fin.ext he
    subst i
    change 0 < (if u.val = s.k then e.T.l else if u.val = s.k+1 then e.T.r else 1) at hp
    rw [ite_eq_left hl] at hp
    obtain ⟨_,j,hj,hf⟩ := e.left hp
    refine ⟨j,?_,hf⟩
    change s.k+j.val = s.shift u.val
    have hj' : j.val = s.left := hj
    simp [Splice.shift,hl,hj']
  have hiw : i = w := Fin.ext (he.trans hr.symm)
  subst i
  change 0 < (if w.val = s.k then e.T.l else if w.val = s.k+1 then e.T.r else 1) at hp
  rw [ite_eq_right (by omega),ite_eq_left hr] at hp
  obtain ⟨_,j,hj,hf⟩ := e.right hp
  refine ⟨j,?_,hf⟩
  change s.k+j.val = s.shift w.val
  have hj' : j.val = s.right := hj
  simp [Splice.shift,hr,hj']

theorem mass_twice (hc : C*mass b ≤ 1) : mass e.d.row ≤ 2*mass b := by
  have hb (j : Fin b.m) : size (b.f j) ≤ mass b :=
    Finset.single_le_sum (f := fun i => size (b.f i)) (fun _ _ => (sizes _).1)
      (Finset.mem_univ j)
  have hl : C * size (b.f u) ≤ 1 := by
    rcases le_total 0 C with hC|hC
    · exact (mul_le_mul_of_nonneg_left (hb u) hC).trans hc
    exact (mul_nonpos_of_nonpos_of_nonneg hC (sizes _).1).trans zero_le_one
  have hp := e.payment.2.trans ((mul_le_of_le_one_left (sizes _).1 hl).trans (hb w))
  linarith only [e.mass_bound,hp]


structure Successor (T : ℝ) (c : SlabData) (r : ℝ) : Prop where
  time : t ≤ r ∧ r ≤ T
  faces : Monotone (slabPos c t) ∧ Monotone (slabPos c r)
  clear : ∀ x ∈ Ioo t r, StrictMono (slabPos c x)
  binary : Binary c r
  incident : r < T → ∃ i j, Incident c r i j
  profile : slabProfile γ b t = slabProfile γ c t
  position : ∀ i : Fin b.m, (splice hi h e.U.F).fits i.val →
    ∃ j : Fin c.m, j.val = (splice hi h e.U.F).shift i.val ∧ slabPos c t j = slabPos b t i
  legal : RowOK γ δ K c
  tails : c.p 0 = base γ ∧ c.p c.m = c.p 0
  same : c = e.d.row ∨ ∃ v, c = restart e.d.row t v
  next : atSite c = atSite e.d.row
  names : ∀ (j : Fin c.m) (i : Fin e.d.row.m), i.val = j.val →
      family (c.f j) = family (e.d.row.f i) ∧ shock (c.f j) = shock (e.d.row.f i)
  follows : Follows δ C b c (splice hi h e.U.F) e.parts.rate
  moves : Carries b c (splice hi h e.U.F) e.parts.rate

theorem successor (H : Box γ D ε K) (hδ : 0 < δ)
    (h₀ : b.p 0 = base γ) (htail : b.p b.m = b.p 0) (hc : C*mass b ≤ 1)
    (hmass : (D+1)*(2*mass b) ≤ D*ε) (ht : t < T) (hb : Binary b t) :
    ∃ c r, e.Successor T c r := by
  have hm : (D+1)*mass e.d.row ≤ D*ε :=
    (mul_le_mul_of_nonneg_left (e.mass_twice hc)
      (add_nonneg H.lip.1.le zero_le_one)).trans hmass
  have tails : e.d.row.p 0 = base γ ∧ e.d.row.p e.d.row.m = e.d.row.p 0 :=
    ⟨e.d.tails.1.trans h₀,e.d.tails.2.trans (htail.trans e.d.tails.1.symm)⟩
  have same (j i : Fin e.d.row.m) (hij : i.val = j.val) :
      family (e.d.row.f j) = family (e.d.row.f i) ∧
      shock (e.d.row.f j) = shock (e.d.row.f i) := by
    rw [Fin.ext hij]
    exact ⟨rfl,rfl⟩
  obtain ⟨binary,alt⟩ := e.advance H hδ hδ h₀ hm
    (show t < T+1 by linarith) hb
  rcases alt with ⟨i,j,hij,_⟩|⟨v,r,hv,hs⟩
  · exact ⟨e.d.row,t,⟨le_rfl,ht.le⟩,⟨e.d.sorted,e.d.sorted⟩,by simp,
      binary,fun _ => ⟨i,j,hij⟩,e.d.profile γ,e.d.shift_pos,e.next,tails,
      Or.inl rfl,rfl,same,e.follows,e.carries⟩
  obtain ⟨τ,hτ,hT,hend,hbin,hinc,hclear⟩ := truncate ht hv
  refine ⟨restart e.d.row t v,τ,⟨hτ.le,hT⟩,⟨hv.start,hend⟩,hclear,hbin,hinc,hs,
    ?_,hv.legal,tails,Or.inr ⟨v,rfl⟩,rfl,same,?_,e.carries⟩
  · intro i hf
    rw [restart_eq]
    exact e.d.shift_pos i hf
  exact e.follows.reset e.next hv.legal rfl same (fun _ _ => rfl)

variable {e}
theorem Successor.length (s : e.Successor T c r) : c.m = e.d.row.m := by
  rcases s.same with rfl|⟨v,rfl⟩ <;> rfl

theorem Successor.position_eq (s : e.Successor T c r)
    {G : FrontHistory} {k : ℕ} (he : G.b k = c) (i : Fin b.m)
    (hf : (splice hi h e.U.F).fits i.val) :
    G.position k t ((splice hi h e.U.F).shift i.val) = slabPos b t i := by
  obtain ⟨j,hj,hpos⟩ := s.position i hf
  rw [FrontHistory.position,he,← hj,dite_eq_left j.isLt]
  exact hpos

end Glass.Refine12.Refined

