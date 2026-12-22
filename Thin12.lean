import Refine12
import History12

/-! A positive fraction acts on every cohort at the incident site. Thus
one cohort chosen on a fine step survives all the way to the observed
front. A portion alive at observation supplies one label throughout. -/
noncomputable section
namespace Glass.Thin12
open New12 Interaction12 Evolution12 Initial12 Inherit12 Refine12 Set

def other (s : Splice) (b : SlabData) (j : ℕ) : ℝ :=
  if j = s.k then atSite b (s.k+1) else if j = s.k+1 then atSite b s.k else 0

def Follows (δ C : ℝ) (b c : SlabData) (s : Splice) (r : ℕ → ℝ) : Prop :=
  ∀ j : Fin c.m, Positive (c.f j) → δ/4 < size (c.f j) →
    ∃ i : Fin b.m, Positive (b.f i) ∧ 0 < r i.val ∧ s.shift i.val = j.val ∧
      size (c.f j) ≤ size (b.f i)*(1+C*other s b i.val)

def Quarter (δ : ℝ) (b : SlabData) : Prop :=
  ∀ j : Fin b.m, Positive (b.f j) → size (b.f j) ≤ δ/4

variable {G : FrontHistory} {ι : Type} [Fintype ι]
  {γ δ C X : ℝ} {K : Set Point} {m : ℕ} {a : Transfers ι G.N}

def value (G : FrontHistory) (a : Transfers ι G.N) (i : ι) (n : ℕ) : ℝ :=
  atSite (G.b n) (a.loc n i)

variable (h : Transfers.Rows G a γ δ X K)
  (init : Quarter δ (G.b 0))
  (step : ∀ k < G.N, Follows δ C (G.b k) (G.b (k+1)) (a.s k) (a.keep k))

include h init step in
theorem survivor (k : ℕ) (hk : k ≤ G.N) (j : Fin (G.b k).m)
    (hp : Positive ((G.b k).f j)) :
    ∃ (i : ι) (t : ℕ), t ≤ k ∧ a.birth i ≤ t ∧ 0 < a.weight i k ∧
      a.loc k i = j.val ∧ value G a i t ∈ Icc (0:ℝ) (δ/4) ∧
      ∀ n ∈ Finset.Ico t k, value G a i (n+1) ≤
        value G a i n * (1+C*other (a.s n) (G.b n) (a.loc n i)) := by
  induction k with
  | zero =>
    obtain ⟨i,hi⟩ := h.occupied 0 hk j.val j.isLt
    have he : a.loc 0 i = j.val := hi.2.2
    refine ⟨i,0,le_rfl,hi.1,hi.2.1,he,?_,by simp⟩
    simpa [value,he,atSite] using
      (show size ((G.b 0).f j) ∈ Icc (0:ℝ) (δ/4) from ⟨(sizes _).1,init j hp⟩)
  | succ k ih =>
    rcases le_or_gt (size ((G.b (k+1)).f j)) (δ/4) with hs|hs
    · obtain ⟨i,hi⟩ := h.occupied (k+1) hk j.val j.isLt
      have he : a.loc (k+1) i = j.val := hi.2.2
      refine ⟨i,k+1,le_rfl,hi.1,hi.2.1,he,?_,by simp⟩
      simpa [value,he,atSite] using
        (show size ((G.b (k+1)).f j) ∈ Icc (0:ℝ) (δ/4) from ⟨(sizes _).1,hs⟩)
    have hk' : k < G.N := hk
    obtain ⟨l,hl,hr,hshift,hsize⟩ := step k hk' j hp hs
    obtain ⟨i,t,ht,hb,hw,he,hfirst,hgrow⟩ := ih hk'.le l hl
    have born := hb.trans ht
    have next : a.loc (k+1) i = j.val := by
      have move : a.loc (k+1) i = (a.s k).shift (a.loc k i) := by
        simp only [Transfers.loc,site,ite_eq_left born]
      rw [move,he,hshift]
    refine ⟨i,t,ht.trans (Nat.le_succ _),hb,?_,next,hfirst,?_⟩
    · rw [Transfers.weight,ite_eq_left hk',ite_eq_left born,he]
      exact mul_pos hr hw
    · intro n hn
      rcases Finset.mem_Ico.mp hn with ⟨htn,hnk⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hnk) with hn'|rfl
      · exact hgrow n (Finset.mem_Ico.mpr ⟨htn,hn'⟩)
      simpa [value,next,he,atSite] using hsize

variable [DecidableEq ι]

include h in
theorem opposite {i : ι} {q : Fin (G.N+1)} {n : ℕ}
    (hd : n < a.cohort.death (i,q)) (hn : n ≤ G.N) (hb : a.birth i ≤ n) :
    (∑ x ∈ MeetingOrder.opposite a.cohort.trace.L a.cohort.trace.R (i,q) n,
      a.cohort.w x) = other (a.s n) (G.b n) (a.loc n i) := by
  let x : Cohort.Label ι G.N := (i,q)
  have hd' : n < a.cohort.trace.death x := hd
  have loc (j : ℕ) : x ∈ occupants a.cohort.trace.s a.cohort.trace.birth
      a.cohort.trace.death a.cohort.trace.start n j ↔ a.loc n i = j := by
    have pos : site a.cohort.trace.s a.cohort.trace.birth a.cohort.trace.start n x =
        a.loc n i := a.cohort.pos x n
    have born : a.cohort.trace.birth x ≤ n := hb
    simp only [occupants,Finset.mem_filter,Finset.mem_univ,true_and,born,hd',pos]
  have hl : (i,q) ∈ a.cohort.trace.L n ↔ a.loc n i = (a.s n).k := loc _
  have hr : (i,q) ∈ a.cohort.trace.R n ↔ a.loc n i = (a.s n).k+1 := loc _
  have L : (∑ y ∈ a.cohort.trace.L n, a.cohort.w y) = atSite (G.b n) (a.s n).k :=
    (a.cohort.row_eq hn _).trans (congrFun (h.read n hn) _)
  have R : (∑ y ∈ a.cohort.trace.R n, a.cohort.w y) = atSite (G.b n) ((a.s n).k+1) :=
    (a.cohort.row_eq hn _).trans (congrFun (h.read n hn) _)
  by_cases he : a.loc n i = (a.s n).k
  · simp only [MeetingOrder.opposite,ite_eq_left (hl.mpr he),other,ite_eq_left he,R]
  by_cases hf : a.loc n i = (a.s n).k+1
  · simp only [MeetingOrder.opposite,ite_eq_right (mt hl.mp he),ite_eq_left (hr.mpr hf),
      other,ite_eq_right he,ite_eq_left hf,L]
  simp only [MeetingOrder.opposite,ite_eq_right (mt hl.mp he),ite_eq_right (mt hr.mp hf),
    other,ite_eq_right he,ite_eq_right hf,Finset.sum_empty]

variable {g : ι → ℕ} (b : a.cohort.Budget g C) (cut : ∀ i, a.kind i = 3 → m+1 ≤ g i)

include init step in
/-- At an intermediate observation time the trajectory is stopped there.
The label is alive on the whole interval used in the growth estimate. -/
theorem origin_at (k : ℕ) (hk : k ≤ G.N) (j : Fin (G.b k).m)
    (hp : Positive ((G.b k).f j)) :
    Origin (h.run b cut) (size ((G.b k).f j)) := by
  obtain ⟨i,t,ht,hb,hw,he,hfirst,hgrow⟩ := survivor h init step k hk j hp
  obtain ⟨q,hq⟩ := a.cohort.death_after (i := i) hk hw
  let v := fun n => value G a i (min n k)
  have endval : value G a i k = size ((G.b k).f j) := by simp [value,he,atSite]
  refine ⟨(i,q),t,v,ht.trans hk,by simp [v,min_eq_right hk,endval],
    by simpa only [v,min_eq_left ht] using hfirst,?_,?_⟩
  · intro n hn _
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hn
    change v (n+1) ≤ v n * (1+C*(∑ x ∈ MeetingOrder.opposite a.cohort.trace.L
      a.cohort.trace.R (i,q) n, a.cohort.w x))
    by_cases he' : n < k
    · rw [opposite h (he'.trans hq) hr.le (hb.trans hl)]
      simpa only [v,min_eq_left (show n+1 ≤ k from he'),min_eq_left he'.le] using
        hgrow n (Finset.mem_Ico.mpr ⟨hl,he'⟩)
    have hn' : k ≤ n := not_lt.mp he'
    simp only [v,min_eq_right hn',min_eq_right (hn'.trans (Nat.le_succ n)),endval]
    exact le_mul_of_one_le_right (sizes _).1 (le_add_of_nonneg_right
      (mul_nonneg b.coeff (Finset.sum_nonneg fun x _ => a.cohort.nonneg x)))
  · intro n hn hl hr
    obtain ⟨htn,hnk⟩ := Finset.mem_Ico.mp hn
    by_cases he' : n < k
    · have ht' := hgrow n (Finset.mem_Ico.mpr ⟨htn,he'⟩)
      rw [← opposite h (he'.trans hq) hnk.le (hb.trans htn)] at ht'
      change (i,q) ∉ a.cohort.trace.L n at hl
      change (i,q) ∉ a.cohort.trace.R n at hr
      simpa [MeetingOrder.opposite,hl,hr,v,min_eq_left (show n+1 ≤ k from he'),
        min_eq_left he'.le] using ht'
    have hn' : k ≤ n := not_lt.mp he'
    simp only [v,min_eq_right hn',min_eq_right (hn'.trans (Nat.le_succ n)),le_refl]

include init step in
theorem traced_at (k : ℕ) (hk : k ≤ G.N) (j : Fin (G.b k).m) :
    Traced (h.run b cut) ((G.b k).f j) := by
  intro p i d he hd hi
  have ho := origin_at h init step b cut k hk j ⟨p,i,d,he,hi,hd⟩
  simpa [he,size,SliceFront.physicalMass,SliceFront.extra,abs_of_pos hd] using ho

include init step in
theorem traced (j : Fin (G.b G.N).m) : Traced (h.run b cut) ((G.b G.N).f j) :=
  traced_at h init step b cut G.N le_rfl j


include h init step b cut in
theorem thin (j : Fin (G.b G.N).m) : Thin δ ((G.b G.N).f j) :=
  thin_traced (h.run b cut) (traced h init step b cut j)

end Glass.Thin12

namespace Glass.Thin12
open New12 Interaction12 Evolution12 Initial12 Inherit12 Refine12 Set

variable {γ δ C X t : ℝ} {K : Set Point} {b c c' : SlabData} {s : Splice}
  {r r' : ℕ → ℝ}

/-- Reselecting speeds changes neither front names nor strength. -/
theorem Follows.reset (h : Follows δ C b c s r)
    (hc : RowOK γ δ K c) (hc' : RowOK γ δ K c')
    (mass : atSite c' = atSite c)
    (names : ∀ (j : Fin c'.m) (i : Fin c.m), i.val = j.val →
      family (c'.f j) = family (c.f i) ∧ shock (c'.f j) = shock (c.f i))
    (rates : ∀ i < b.m, r' i = r i) :
    Follows δ C b c' s r' := by
  intro j hp hz
  have hm : size (c'.f j) = atSite c j.val := by rw [← mass]; simp [atSite]
  have hj : j.val < c.m := by
    by_contra hn
    have hpos := (hc' j).2.2.2
    rw [hm,atSite,dite_eq_right hn] at hpos
    exact (lt_irrefl _) hpos
  let i : Fin c.m := ⟨j.val,hj⟩
  have he : size (c'.f j) = size (c.f i) := hm.trans (dite_eq_left hj)
  have hn := names j i rfl
  have hp' : Positive (c.f i) := by
    rw [positive_iff (hc i).2.2.2,← hn.1,← hn.2]
    exact (positive_iff (hc' j).2.2.2).mp hp
  obtain ⟨l,hl,hr,hs,hg⟩ := h i hp' (hz.trans_eq he)
  exact ⟨l,hl,by rw [rates l.val l.isLt]; exact hr,hs,he.trans_le hg⟩

theorem follows_parts {d : Replace b t s} (p : Replace.Portions d)
    (middle : ∀ j : Fin s.w, Positive (d.localFront j) → δ/4 < size (d.localFront j) →
      ∃ i : Fin b.m, Positive (b.f i) ∧ 0 < p.rate i.val ∧ s.shift i.val = s.k+j.val ∧
        size (d.localFront j) ≤ size (b.f i)*(1+C*other s b i.val)) :
    Follows δ C b d.row s p.rate := by
  intro j hp hz
  have hr := d.room
  have hj : j.val < b.m-2+s.w := j.isLt
  have outer (i : Fin b.m) (hn : i.val ≠ s.k) (hn' : i.val ≠ s.k+1)
      (he : d.row.f j = b.f i) (hs : s.shift i.val = j.val) :
      ∃ i : Fin b.m, Positive (b.f i) ∧ 0 < p.rate i.val ∧ s.shift i.val = j.val ∧
        size (d.row.f j) ≤ size (b.f i)*(1+C*other s b i.val) := by
    rw [he] at hp
    refine ⟨i,hp,?_,hs,?_⟩
    · simp [Replace.Portions.rate,hn,hn']
    simp [other,hn,hn',he]
  by_cases hb : j.val < s.k
  · apply outer ⟨j.val,by omega⟩ (by dsimp; omega) (by dsimp; omega)
    · change d.front' j = _
      unfold Replace.front'; rw [dite_eq_left hb]
    simp [Splice.shift,hb]
  by_cases hm : j.val < s.k+s.w
  · let l : Fin s.w := ⟨j.val-s.k,by omega⟩
    have he : d.row.f j = d.localFront l := by
      change d.front' j = _
      unfold Replace.front'; rw [dite_eq_right hb,dite_eq_left hm]
    rw [he] at hp hz ⊢
    obtain ⟨i,hi,hrate,hshift,hg⟩ := middle l hp hz
    exact ⟨i,hi,hrate,hshift.trans (Nat.add_sub_of_le (not_lt.mp hb)),hg⟩
  apply outer ⟨j.val-s.w+2,by omega⟩ (by dsimp; omega) (by dsimp; omega)
  · change d.front' j = _
    unfold Replace.front'; rw [dite_eq_right hb,dite_eq_right hm]
  change s.shift (j.val-s.w+2) = j.val
  unfold Splice.shift
  split_ifs <;> omega

end Glass.Thin12

namespace Glass.Refine12.Refined
open New12 Initial12 Interaction12 Evolution12 Inherit12 Thin12
variable {γ δ ε C t : ℝ} {K : Set Point} {b : SlabData} {u w : Fin b.m}
  {hi : Incident b t u w} {h : RowOK γ δ K b} {simple : Bool}
  (e : Refined γ δ ε C K simple hi h)

/-- Rates and fresh amounts on the actual replacement in the full row. -/
def parts : Replace.Portions e.d where
  L := e.T.l
  R := e.T.r
  fresh := e.T.fresh
  left := e.T.hl
  right := e.T.hr
  fitsL hp := (e.left hp).1.1 rfl
  fitsR hp := (e.right hp).1.2 hi.1
  size_eq i := by
    have he : atSite b (splice hi h e.U.F).k = size (b.f u) := by simp [atSite,splice]
    have hf : atSite b ((splice hi h e.U.F).k+1) = size (b.f w) := by
      change atSite b (u.val+1) = _
      rw [← hi.1]
      simp [atSite]
    rw [he,hf]
    exact e.exactSize i

theorem follows : Follows δ C b e.d.row (splice hi h e.U.F) e.parts.rate := by
  apply follows_parts
  intro j hp hz
  let s := splice hi h e.U.F
  have hl : u.val = s.k := rfl
  have hr : w.val = s.k+1 := hi.1
  rcases e.unique_source j hp hz with ⟨hlink,_,hg⟩|⟨hlink,_,hg⟩
  · refine ⟨u,hlink.2.2.1,?_,?_,?_⟩
    · change 0 < if u.val = s.k then e.T.l else if u.val = s.k+1 then e.T.r else 1
      rw [ite_eq_left hl]
      exact hlink.2.1
    · change s.shift u.val = s.k + j.val
      have he : j.val = s.left := hlink.1
      simp [Splice.shift,hl,he]
    · have he : other s b u.val = size (b.f w) := by
        rw [other,ite_eq_left hl,← hr]
        simp [atSite]
      rw [← he] at hg
      exact hg
  refine ⟨w,hlink.2.2.1,?_,?_,?_⟩
  · change 0 < if w.val = s.k then e.T.l else if w.val = s.k+1 then e.T.r else 1
    rw [ite_eq_right (by omega),ite_eq_left hr]
    exact hlink.2.1
  · change s.shift w.val = s.k + j.val
    have he : j.val = s.right := hlink.1
    simp [Splice.shift,hr,he]
  · have he : other s b w.val = size (b.f u) := by
      rw [other,ite_eq_right (by omega),ite_eq_left hr,← hl]
      simp [atSite]
    rw [← he] at hg
    exact hg

end Glass.Refine12.Refined


namespace Glass.New12.Births
open Interaction12 Initial12 Evolution12 Thin12 Inherit12 Refine12
variable {G : FrontHistory} {γ δ X C : ℝ} {K : Set Point} {B m : ℕ}
  {z : Births G.N B} {u : Routing G.N}
  (h : Record (G := G) z u γ δ X K) (p : Policy G z u m)
  (hc : 0 ≤ C)
  (small : 8*C*(∑ j ∈ Finset.Ico (z.first 0) (z.first 0+B), z.fund 0 j) ≤ 1)
  (cost : ∀ k < G.N, (∑ j ∈ Finset.Ico (z.first (k+1)) (z.first (k+1)+B), z.fund (k+1) j)
      ≤ C * atSite (G.b k) (u.s k).k * atSite (G.b k) ((u.s k).k+1))
  (init : Quarter δ (G.b 0))
  (step : ∀ k < G.N, Follows δ C (G.b k) (G.b (k+1)) (u.s k) (u.keep k))

include init step in
theorem Record.traced (j : Fin (G.b G.N).m) :
    Traced (h.rows.run (z.budget u h.rows hc small cost) p.cut) ((G.b G.N).f j) :=
  Thin12.traced h.rows init step _ _ j

include h p hc small cost init step in
theorem Record.thin (j : Fin (G.b G.N).m) : Thin δ ((G.b G.N).f j) :=
  thin_traced _ (h.traced p hc small cost init step j)

include h p hc small cost init step in
theorem Record.thin_at (k : ℕ) (hk : k ≤ G.N) (j : Fin (G.b k).m) :
    Thin δ ((G.b k).f j) :=
  thin_traced _ (Thin12.traced_at h.rows init step (z.budget u h.rows hc small cost)
    p.cut k hk j)

end Glass.New12.Births


namespace Glass.Thin12
open New12 Interaction12 Evolution12 Initial12 Inherit12 Refine12 Set

theorem quarter {γ δ : ℝ} {K : Set Point} {b : SlabData}
    (fine : RowOK γ (δ/4) K b) : Quarter δ b :=
  fun j hp => wave_size (fine j) hp

/-- Uniform continuation of an incident pair. The initial mass and
the local history imply the smallness and fan bounds for the solver. -/
theorem continuation {γ D ε : ℝ} {K : Set Point} (H : Box γ D ε K) (hK : IsCompact K) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ {G : FrontHistory} {δ X : ℝ} {B m : ℕ}
        {z : Births G.N B} {u : Births.Routing G.N}
        (h : Births.Record (G := G) z u γ δ X K), Births.Policy G z u m →
        0 < δ → 8*C*(z.track u).cohort.initial ≤ 1 → 2*(z.track u).cohort.initial ≤ ρ →
        (∀ k < G.N, (∑ j ∈ Finset.Ico (z.first (k+1)) (z.first (k+1)+B), z.fund (k+1) j)
          ≤ C * atSite (G.b k) (u.s k).k * atSite (G.b k) ((u.s k).k+1)) →
        Quarter δ (G.b 0) →
        (∀ k < G.N, Follows δ C (G.b k) (G.b (k+1)) (u.s k) (u.keep k)) →
        ∀ {i j : Fin (G.b G.N).m} (hi : Incident (G.b G.N) (G.t (G.N+1)) i j)
          (simple : Bool),
          Nonempty (Refined γ δ ε C K simple hi (h.legal G.N le_rfl)) := by
  obtain ⟨ρ,C,hρ,hC,solve⟩ := resolved H hK
  refine ⟨ρ,C,hρ,hC,?_⟩
  intro G δ X B m z u h p hδ small cap cost init step i j hi simple
  rw [z.initial u] at small
  have thin' := h.thin p hC.le small cost init step
  let r := h.rows.run (z.budget u h.rows hC.le small cost) p.cut
  have hmass : mass (G.b G.N) ≤ ρ := by
    refine (r.mass_bounds G.N le_rfl).1.trans ?_
    change 2*(z.track u).cohort.trace.order.stock (z.track u).cohort.w 0 ≤ ρ
    rw [(z.track u).cohort.stock]
    exact cap
  exact solve hi (h.legal G.N le_rfl) hδ (h.tails G.N le_rfl).1 (h.faces G.N le_rfl).2
    hmass (thin' i) (thin' j) simple

end Glass.Thin12

