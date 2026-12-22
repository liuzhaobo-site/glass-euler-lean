import Inherit12
import Next.LaxGap

/-! Mesh selection by origin. The local two-site problem has the exact
incident states and strengths. Its speeds may be reset to the shock
speeds, without changing either the event time or the original row.
The same resolved fan is then spliced into the full row. -/
noncomputable section
open Set Metric Real
namespace Glass.Refine12
open Initial12 Interaction12 Inherit12 New12 Evolution12

variable {γ δ ξ C ε D t s v x y ρ : ℝ} {K : Set Point}
  {p q r : Point} {l a : SliceFront} {i : Fin 3}

def Positive (f : SliceFront) := ∃ p i d, f = .wave p i d ∧ i ≠ 1 ∧ 0 < d

def Thin (δ : ℝ) (f : SliceFront) := Positive f → size f ≤ δ/2

def sound (γ : ℝ) (p : Point) := acousticC γ p.1 p.2.2

def Between (γ : ℝ) (f : SliceFront) (p q : Point) (s : ℝ) :=
  (family f = 0 → -sound γ q < s ∧ s < -sound γ p) ∧
  (family f = 2 → sound γ q < s ∧ s < sound γ p)

def Gap (γ ρ : ℝ) :=
  ∀ q S d : ℝ, 0 < d → d ≤ ρ →
    let pre := acousticC γ q S
    let shock := pre * chi γ d
    let post := acousticC γ (q+d) (S+jump γ d)
    pre < post ∧ 3*pre + post < 4*shock ∧ 4*shock < pre + 3*post

theorem tighten (H : Box γ D ε K) (hg : Gap γ ρ) (hξ : 0 < ξ)
    (h : Legal γ δ K l p q s) (hn : ¬ Positive l)
    (hp : p ∈ closedBall (base γ) (D*ε)) (hq : q ∈ closedBall (base γ) (D*ε))
    (hz : size l ≤ ρ) (he : size l ≤ ε) :
    ∃ u, Legal γ ξ K l p q u ∧ Between γ l p q u := by
  cases l with
  | auxiliary e =>
    exact ⟨s,h,by simp [Between,family]⟩
  | wave b j d =>
    obtain ⟨hb,hq',ha⟩ := h.1
    subst b
    have hm : d ≤ 0 ∨ j = 1 := or_iff_not_imp_right.mpr fun h' =>
      le_of_not_gt fun hd => hn ⟨p,j,d,rfl,h',hd⟩
    let u := rowShockSpeed γ j d p
    have hu : FrontAccuracy γ ξ K p j d u := by
      refine ⟨ha.1,ha.2.1,ha.2.2.1,?_⟩
      simpa only [ite_eq_left hm,u,sub_self,abs_zero] using hξ.le
    have hd := h.2.2.2
    simp only [size,SliceFront.physicalMass,SliceFront.extra,add_zero] at hd hz he
    have hneg (h' : j ≠ 1) : d < 0 :=
      lt_of_le_of_ne (hm.resolve_right h') (abs_pos.mp hd)
    have hx := abs_le.mp (H.band p hp (-d) (by rwa [abs_neg]))
    have hy := abs_le.mp (H.band q hq (-d) (by rwa [abs_neg]))
    refine ⟨u,⟨⟨rfl,hq',hu⟩,?_,?_,h.2.2.2⟩,?_⟩
    · fin_cases j
      · simp [Motion,SignedMotion,SliceFront.Moves,family,u,rowShockSpeed,-abs_mul,abs_le]
        repeat' first | constructor | linarith only [hx]
      · simp [Motion,SignedMotion,SliceFront.Moves,family,u,rowShockSpeed]
      · have eq : u = acousticC γ q.1 q.2.2 * chi γ (-d) := by rw [hq']; rfl
        simp [Motion,SignedMotion,SliceFront.Moves,family,eq,-abs_mul,abs_le]
        repeat' first | constructor | linarith only [hy]
    · fin_cases j
      · simp [Range,family,u,rowShockSpeed]
        constructor <;> linarith only [hx]
      · simp [Range,family,u,rowShockSpeed]
      · have eq : u = acousticC γ q.1 q.2.2 * chi γ (-d) := by rw [hq']; rfl
        simp [Range,family,eq]
        constructor <;> linarith only [hy]
    · fin_cases j
      · have h' := hneg (by decide)
        rw [abs_of_neg h'] at hz
        have H' := hg p.1 p.2.2 (-d) (neg_pos.mpr h') hz
        dsimp only at H'
        simp [Between,family,u,rowShockSpeed,hq',sound,spaceWave,max_eq_left (neg_pos.mpr h').le,
          sub_eq_add_neg]
        constructor <;> linarith only [H']
      · simp [Between,family]
      · have h' := hneg (by decide)
        rw [abs_of_neg h'] at hz
        have H' := hg q.1 q.2.2 (-d) (neg_pos.mpr h') hz
        have eq : u = acousticC γ q.1 q.2.2 * chi γ (-d) := by rw [hq']; rfl
        have hq₁ : q.1+ -d = p.1 := by simp [hq',spaceWave]
        have hq₂ : q.2.2+jump γ (-d) = p.2.2 := by
          simp [hq',spaceWave,max_eq_left (neg_pos.mpr h').le]
        dsimp only at H'
        rw [hq₁,hq₂] at H'
        simp [Between,family,eq,sound]
        constructor <;> linarith only [H']

theorem approach (hl : Legal γ ξ K l p q s) (hr : Legal γ ξ K a q r v)
    (h₁ : Between γ l p q s) (h₂ : Between γ a q r v)
    (h : family a ≤ family l) (hm : family l ≠ 1 ∨ family a ≠ 1)
    (ha : family a ≠ 3) : v < s := by
  rcases h.eq_or_lt with he|he
  · have hb : family a = 0 ∨ family a = 2 := by omega
    rcases hb with hb|hb
    · exact ((h₂.1 hb).2).trans (h₁.1 (he.symm.trans hb)).1
    exact ((h₂.2 hb).2).trans (h₁.2 (he.symm.trans hb)).1
  exact hr.2.2.1.lt hl.2.2.1 he

theorem relax (h : Legal γ ξ K l p q s) (hd : ξ ≤ δ) : Legal γ δ K l p q s := by
  refine ⟨?_,h.2⟩
  cases l with
  | auxiliary e => exact h.1
  | wave b i d =>
    obtain ⟨hb,hq,hp,hp',hz,hs⟩ := h.1
    refine ⟨hb,hq,hp,hp',hz,?_⟩
    split at hs
    · rename_i hm
      rw [ite_eq_left hm]
      exact hs.trans hd
    rename_i hm
    rw [ite_eq_right hm]
    exact ⟨hs.1.trans hd,hs.2⟩

variable {b : SlabData} {u w : Fin b.m} {hi : Incident b t u w}
  {h : RowOK γ δ K b} {simple : Bool}

theorem all_near (H : Box γ D ε K) (h : RowOK γ δ K b) (h₀ : b.p 0 = base γ)
    (hm : (D+1)*mass b ≤ D*ε) (j : ℕ) (hj : j ≤ b.m) :
    b.p j ∈ closedBall (base γ) (D*ε) := by
  have hD := H.lip.1
  have ht : (∑ i : Fin b.m, ‖b.p (i.val+1)-b.p i.val‖) ≤ (D+1)*mass b := by
    rw [mass,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have ha := (h i).1
    cases he : b.f i with
    | auxiliary e =>
      rw [he] at ha
      rw [ha.2.2.1,size,SliceFront.physicalMass,SliceFront.extra,zero_add]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    | wave p k d =>
      rw [he] at ha
      rw [ha.2.1,size,SliceFront.physicalMass,SliceFront.extra,add_zero]
      exact (H.lip.2 k _ ha.2.2.1 d ha.2.2.2.2.1).trans
        (mul_le_mul_of_nonneg_right (lt_add_one D).le (abs_nonneg d))
  rw [Fin.sum_univ_eq_sum_range (fun k => ‖b.p (k+1)-b.p k‖)] at ht
  rw [mem_closedBall,dist_eq_norm,← h₀,← Finset.sum_range_sub b.p j]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hj) (fun _ _ _ => norm_nonneg _)).trans (ht.trans hm))

def pair (b : SlabData) (u w : Fin b.m) (s v : ℝ) : SlabData :=
  ⟨2,fun j => b.p (u.val+j),fun i => if i.val = 0 then b.f u else b.f w,
    fun i => if i.val = 0 then s else v,fun _ => 0⟩

def fst (b : SlabData) (u w : Fin b.m) (s v : ℝ) : Fin (pair b u w s v).m := ⟨0,by change 0 < 2; decide⟩
def snd (b : SlabData) (u w : Fin b.m) (s v : ℝ) : Fin (pair b u w s v).m := ⟨1,by change 1 < 2; decide⟩

theorem pair_ok (hi : Incident b t u w)
    (hl : Legal γ ξ K (b.f u) (b.p u.val) (b.p w.val) s)
    (hr : Legal γ ξ K (b.f w) (b.p w.val) (b.p (w.val+1)) v) :
    RowOK γ ξ K (pair b u w s v) := by
  intro j
  change Fin 2 at j
  rw [hi.1] at hl hr
  fin_cases j
  · exact hl
  exact hr

theorem pair_hit (b : SlabData) (u w : Fin b.m) (hs : v < s) :
    Incident (pair b u w s v) 0 (fst b u w s v) (snd b u w s v) := by
  exact ⟨rfl,by simp [fst,snd,slabPos,pair],hs⟩


theorem thin_room (_hc : 0 ≤ C) (hd : 0 < δ) (hh : Thin δ l)
    (hw : C*size a ≤ 1/4) : Room C δ l (size a) := by
  intro p i x he hx hi
  have h₁ := hh ⟨p,i,x,he,hi,hx⟩
  rw [he,size,SliceFront.physicalMass,SliceFront.extra,add_zero,abs_of_pos hx] at h₁
  linarith only [h₁,hd,mul_le_mul_of_nonneg_left hw hx.le]

theorem active_cost (hd : 0 < δ) (hx : Thin δ l) (hy : Thin δ a)
    (hl : C*size l ≤ 1/4) (hr : C*size a ≤ 1/4)
    (h : Positive l ∨ Positive a) : C*size l*size a ≤ δ/4 := by
  rcases h with h|h
  · linarith only [hx h,hd,mul_le_mul_of_nonneg_left hr (sizes l).1]
  linarith only [hy h,hd,mul_le_mul_of_nonneg_right hl (sizes a).1]

/-- Only the incident pair is processed on the finer mesh. All
velocities stored here are local to the zero-duration pair problem. -/
structure Choice (γ δ C : ℝ) (K : Set Point)
    {b : SlabData} {t : ℝ} {u w : Fin b.m} (_ : Incident b t u w) where
  mesh : ℝ
  bounds : mesh ∈ Icc (δ/4) δ
  s : ℝ
  v : ℝ
  fast : v < s
  ok : RowOK γ mesh K (pair b u w s v)
  left : Room C mesh (b.f u) (size (b.f w))
  right : Room C mesh (b.f w) (size (b.f u))
  origin : mesh = δ/4 ∨ C*size (b.f u)*size (b.f w) ≤ δ/4

theorem choice (H : Box γ D ε K) (hg : Gap γ ρ) (hi : Incident b t u w)
    (h : RowOK γ δ K b) (h₀ : b.p 0 = base γ) (hd : 0 < δ)
    (hc : 0 ≤ C) (hm : (D+1)*mass b ≤ D*ε) (hm' : mass b ≤ ρ) (he : mass b ≤ ε)
    (hs : C*mass b ≤ 1/4) (hx : Thin δ (b.f u)) (hy : Thin δ (b.f w)) :
    Nonempty (Choice γ δ C K hi) := by
  have hb (j : Fin b.m) : size (b.f j) ≤ mass b :=
    Finset.single_le_sum (fun i _ => (sizes (b.f i)).1) (Finset.mem_univ j)
  have hC (j : Fin b.m) : C*size (b.f j) ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (hb j) hc).trans hs
  have hl := h u
  rw [← hi.1] at hl
  by_cases hp : Positive (b.f u) ∨ Positive (b.f w)
  · exact ⟨⟨δ,⟨by linarith,le_rfl⟩,b.s u,b.s w,hi.2.2,pair_ok hi hl (h w),
      thin_room hc hd hx (hC w),thin_room hc hd hy (hC u),
      Or.inr (active_cost hd hx hy (hC u) (hC w) hp)⟩⟩
  obtain ⟨hu,hw⟩ := not_or.mp hp
  have hn := all_near H h h₀ hm
  have hδ : 0 < δ/4 := by positivity
  obtain ⟨s,hs,hsl⟩ := tighten H hg hδ hl hu (hn _ u.isLt.le) (hn _ w.isLt.le)
    ((hb u).trans hm') ((hb u).trans he)
  obtain ⟨v,hv,hvr⟩ := tighten H hg hδ (h w) hw (hn _ w.isLt.le) (hn _ w.isLt)
    ((hb w).trans hm') ((hb w).trans he)
  have h₃ : family (b.f w) ≠ 3 := by
    intro h₃
    exact hi.2.2.not_ge ((abs_le.mp hl.2.1.1).2.trans_eq ((h w).2.2.1.2.2.2 h₃).symm)
  have hsv := approach hs hv hsl hvr (h.sort hi).1 (h.sort hi).2 h₃
  exact ⟨⟨δ/4,⟨le_rfl,by linarith⟩,s,v,hsv,pair_ok hi hs hv,
    fun p i x e hx hi => False.elim (hu ⟨p,i,x,e,hi,hx⟩),
    fun p i x e hx hi => False.elim (hw ⟨p,i,x,e,hi,hx⟩),Or.inl rfl⟩⟩

theorem wave_size (h : Legal γ δ K l p q s) (hp : Positive l) : size l ≤ δ := by
  obtain ⟨p,i,d,rfl,hi,hd⟩ := hp
  have hf := h.1.2.2.2.2.2
  rw [ite_eq_right (not_or.mpr ⟨hd.not_ge,hi⟩)] at hf
  simpa [size,SliceFront.physicalMass,SliceFront.extra,abs_of_pos hd] using hf.1

theorem positive_iff (h : 0 < size l) :
    Positive l ↔ (family l = 0 ∨ family l = 2) ∧ shock l = none := by
  constructor
  · rintro ⟨q,i,d,rfl,hi,hd⟩
    exact ⟨by fin_cases i <;> simp [family] at hi ⊢,by simp [shock,hd.le]⟩
  rintro ⟨hf,hs⟩
  cases l with
  | auxiliary e => simp [family] at hf
  | wave p i d =>
    have hi : i ≠ 1 := by intro he; subst i; simp [family] at hf
    have hn : 0 ≤ d := by simpa [shock,hi] using hs
    have hne : d ≠ 0 := by simpa [size,SliceFront.physicalMass,SliceFront.extra] using h
    exact ⟨p,i,d,rfl,hi,lt_of_le_of_ne hn hne.symm⟩

theorem no_joint (h : RowOK γ δ K b) (hi : Incident b t u w)
    (hl : Positive (b.f u)) (hr : Positive (b.f w)) :
    family (b.f u) ≠ family (b.f w) := by
  intro he
  obtain ⟨p,i,x,hu,hi',hx⟩ := hl
  obtain ⟨q,j,y,hw,hj',hy⟩ := hr
  have h₁ := h u
  have h₂ := h w
  rw [hu,← hi.1] at h₁
  rw [hw] at h₂
  rw [hu,hw] at he
  have hp : p = b.p u.val := h₁.1.1
  have hq : q = b.p w.val := h₂.1.1
  subst p q
  have hij : i = j := by simpa [family] using he
  exact hy.not_ge (sign_meeting h₁ h₂ hi.2.2 hij hx)


def Link (incoming out : SliceFront) (rate : ℝ) (slot j : ℕ) : Prop :=
  j = slot ∧ 0 < rate ∧ Positive incoming ∧ family out = family incoming ∧
    shock out = shock incoming

/-- A new positive step starts on the fine mesh. A continuing positive
step has exactly one positive incoming source and grows by at most
the usual multiplicative factor. -/
def Source (C δ : ℝ) (l a out : SliceFront) (α β : ℝ) (k m j : ℕ) :=
  Positive out →
    size out ≤ δ/4 ∨
    (Link l out α k j ∧ size out ≤ size l * (1+C*size a)) ∨
    (Link a out β m j ∧ size out ≤ size a * (1+C*size l))

theorem source {h : RowOK γ ξ K b}
    (U : Update γ ξ ε C K simple hi h) (T : Transfer U)
    (ho : ξ = δ/4 ∨ C*size (b.f u)*size (b.f w) ≤ δ/4)
    (j : Fin (splice hi h U.F).w) :
    Source C δ (b.f u) (b.f w) (U.d.localFront j)
      T.l T.r (splice hi h U.F).left (splice hi h U.F).right j.val := by
  intro hp
  have hg := U.fan.valid.2.2.1 j.val j.isLt
  rw [← U.steps j] at hg
  rcases ho with ho|ho
  · exact Or.inl ((wave_size hg hp).trans_eq ho)
  have hc : T.fresh j ≤ C*size (b.f u)*size (b.f w) :=
    (Finset.single_le_sum (f := T.fresh) (fun k _ => T.nonneg k)
      (Finset.mem_univ j)).trans (Transfer.bilinear U T)
  let L := if j.val = (splice hi h U.F).left then T.l*size (b.f u) else 0
  let R := if j.val = (splice hi h U.F).right then T.r*size (b.f w) else 0
  have he : size (U.d.localFront j) = L+R+T.fresh j := T.exactSize j
  have hl (hh : 0 < L) : Link (b.f u) (U.d.localFront j) T.l (splice hi h U.F).left j.val ∧
      L ≤ size (b.f u) := by
    unfold L at hh ⊢
    split at hh
    case isFalse => exact False.elim (lt_irrefl _ hh)
    rename_i hslot
    have hrate := pos_of_mul_pos_left hh (sizes _).1
    obtain ⟨_,k,hk,hf,hs⟩ := T.left hrate
    have hj : k = j := Fin.ext (hk.trans hslot.symm)
    subst k
    have hi := (positive_iff hg.2.2.2).mp hp
    rw [hf,hs] at hi
    rw [ite_eq_left hslot]
    exact ⟨⟨hslot,hrate,(positive_iff (h u).2.2.2).mpr hi,hf,hs⟩,
      mul_le_of_le_one_left (sizes _).1 T.hl.2⟩
  have hr (hh : 0 < R) : Link (b.f w) (U.d.localFront j) T.r (splice hi h U.F).right j.val ∧
      R ≤ size (b.f w) := by
    unfold R at hh ⊢
    split at hh
    case isFalse => exact False.elim (lt_irrefl _ hh)
    rename_i hslot
    have hrate := pos_of_mul_pos_left hh (sizes _).1
    obtain ⟨_,k,hk,hf,hs⟩ := T.right hrate
    have hj : k = j := Fin.ext (hk.trans hslot.symm)
    subst k
    have hi := (positive_iff hg.2.2.2).mp hp
    rw [hf,hs] at hi
    rw [ite_eq_left hslot]
    exact ⟨⟨hslot,hrate,(positive_iff (h w).2.2.2).mpr hi,hf,hs⟩,
      mul_le_of_le_one_left (sizes _).1 T.hr.2⟩
  rcases lt_or_ge 0 L with hL|hL
  · obtain ⟨hlink,hle⟩ := hl hL
    have hR : R ≤ 0 := by
      by_contra! h'
      have hlink' := (hr h').1
      exact no_joint h hi hlink.2.2.1 hlink'.2.2.1
        (hlink.2.2.2.1.symm.trans hlink'.2.2.2.1)
    exact Or.inr (Or.inl ⟨hlink,by linarith only [he,hc,hle,hR]⟩)
  rcases lt_or_ge 0 R with hR|hR
  · obtain ⟨hlink,hle⟩ := hr hR
    exact Or.inr (Or.inr ⟨hlink,by linarith only [he,hc,hle,hL]⟩)
  exact Or.inl (le_trans (b := T.fresh j) (by linarith only [he,hL,hR]) (hc.trans ho))

/-- The local incident problem and the full-row replacement share all
positions within the outgoing fan, including the two survivor slots. -/
structure Refined (γ δ ε C : ℝ) (K : Set Point) (simple : Bool)
    {b : SlabData} {t : ℝ} {u w : Fin b.m} (hi : Incident b t u w)
    (h : RowOK γ δ K b) where
  c : Choice γ δ C K hi
  U : Update γ c.mesh ε C K simple (pair_hit b u w c.fast) c.ok
  T : Transfer U
  d : Replace b t (splice hi h U.F)
  free : d.LocalSpeeds
  next : RowOK γ δ K d.row
  steps : ∀ j, d.localFront j = U.d.localFront j
  states : d.localState = U.d.localState
  vel : d.velocity = speeds b u.val U.F

namespace Refined
variable (e : Refined γ δ ε C K simple hi h)

theorem width (hδ : 0 < δ) (hε : 0 < ε) :
    (splice hi h e.U.F).w ≤ 2*cap ε (δ/4)+2 := by
  have hh : cap ε e.c.mesh ≤ cap ε (δ/4) :=
    Nat.succ_le_succ (Nat.ceil_mono (div_le_div_of_nonneg_left hε.le
      (by positivity : 0 < δ/4) e.c.bounds.1))
  exact e.U.width.trans (by omega)

theorem origin (j : Fin (splice hi h e.U.F).w) :
    Source C δ (b.f u) (b.f w) (e.d.localFront j) e.T.l e.T.r
      (splice hi h e.U.F).left (splice hi h e.U.F).right j.val := by
  rw [e.steps]
  exact source e.U e.T e.c.origin j

theorem exactSize (j : Fin (splice hi h e.U.F).w) :
    size (e.d.localFront j) =
      (if j.val = (splice hi h e.U.F).left then e.T.l*size (b.f u) else 0) +
      (if j.val = (splice hi h e.U.F).right then e.T.r*size (b.f w) else 0) + e.T.fresh j := by
  rw [e.steps]
  exact e.T.exactSize j

theorem payment :
    (∑ j, e.T.fresh j) ≤ e.U.E.charge e.U.A ∧
    e.U.E.charge e.U.A ≤ C*size (b.f u)*size (b.f w) :=
  ⟨e.T.cost,e.U.paid.2.2⟩

theorem left (hl : 0 < e.T.l) : (splice hi h e.U.F).fits u.val ∧
    ∃ j : Fin (splice hi h e.U.F).w, j.val = (splice hi h e.U.F).left ∧
      family (e.d.localFront j) = family (b.f u) ∧ shock (e.d.localFront j) = shock (b.f u) := by
  obtain ⟨hf,j,hj,h₁,h₂⟩ := e.T.left hl
  refine ⟨⟨fun _ => hf.1 rfl,fun hh => ?_⟩,j,hj,?_⟩
  · change u.val = u.val+1 at hh
    omega
  exact ⟨(congrArg family (e.steps j)).trans h₁,(congrArg shock (e.steps j)).trans h₂⟩

theorem right (hr : 0 < e.T.r) : (splice hi h e.U.F).fits w.val ∧
    ∃ j : Fin (splice hi h e.U.F).w, j.val = (splice hi h e.U.F).right ∧
      family (e.d.localFront j) = family (b.f w) ∧ shock (e.d.localFront j) = shock (b.f w) := by
  obtain ⟨hf,j,hj,h₁,h₂⟩ := e.T.right hr
  refine ⟨⟨fun hh => ?_,fun _ => hf.2 rfl⟩,j,hj,?_⟩
  · change w.val = u.val at hh
    have := hi.1
    omega
  exact ⟨(congrArg family (e.steps j)).trans h₁,(congrArg shock (e.steps j)).trans h₂⟩

end Refined


theorem install (H : Box γ D ε K) (hδ : 0 < δ)
    (hi : Incident b t u w) (h : RowOK γ δ K b) (hm : Monotone (slabPos b t))
    (hc : 0 ≤ C) (c : Choice γ δ C K hi)
    {E : WaveEvent} {A : WaveEvent.Result} {B : ℝ}
    (he : Input simple (b.f u) (b.f w) E)
    (hs : WaveEvent.Solves γ C (b.p u.val) E A)
    (hB : 0 ≤ B) (hp : ‖b.p u.val-base γ‖ ≤ D*B)
    (hb : B+(|A.1.1|+|A.1.2.1|+|A.1.2.2|) ≤ ε) :
    Nonempty (Refined γ δ ε C K simple hi h) := by
  have hu := h u
  rw [← hi.1] at hu
  obtain ⟨_,hq,_,_,heq⟩ := he.data hu (h w)
  have hz := hs.1.trans heq
  have hξ : 0 < c.mesh := (by positivity : 0 < δ/4).trans_le c.bounds.1
  obtain ⟨F,hF,hwidth⟩ := Fan.exists_fan H hξ hB hp hb (by rwa [hz])
  have hv := hF.valid
  rw [hz] at hv
  let b' := pair b u w c.s c.v
  let i := fst b u w c.s c.v
  let j := snd b u w c.s c.v
  have hi' : Incident b' 0 i j := pair_hit b u w c.fast
  have hm' : Monotone (slabPos b' 0) := by
    intro k m _
    simp [slabPos,b',pair]
  have hv' : F.row.Valid γ c.mesh K (b'.p i.val) (b'.p (j.val+1)) := by
    rw [hi.1] at hv
    exact hv
  obtain ⟨d,hfree,hnext,hfront,hstate,hvel⟩ := splice_fan hi' hm' c.ok hv'
  let U : Update γ c.mesh ε C K simple (pair_hit b u w c.fast) c.ok :=
    ⟨E,A,F,he,hs,hF,hwidth,d,hfree,hnext,hfront,hstate,hvel⟩
  obtain ⟨T⟩ := transfer U hc hξ c.left c.right
  have hv'' : F.row.Valid γ δ K (b.p u.val) (b.p (w.val+1)) :=
    ⟨hv.1,hv.2.1,fun j hj => relax (hv.2.2.1 j hj) c.bounds.2,hv.2.2.2⟩
  obtain ⟨d',hfree',hnext',hfront',hstate',hvel'⟩ := splice_fan hi hm h hv''
  exact ⟨⟨c,U,T,d',hfree',hnext',fun j => (hfront' j).trans (hfront j).symm,
    hstate'.trans hstate.symm,hvel'⟩⟩

/-- Uniform near the normalized background, independent of δ. With an
incoming positive acoustic step, the product estimate alone controls
all new positive steps. Otherwise the entire fan uses the fine mesh. -/
theorem resolved (H : Box γ D ε K) (hK : IsCompact K) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
    ∀ {b : SlabData} {t δ : ℝ} {u w : Fin b.m} (hi : Incident b t u w)
      (h : RowOK γ δ K b), 0 < δ → b.p 0 = base γ → Monotone (slabPos b t) →
      mass b ≤ ρ → Thin δ (b.f u) → Thin δ (b.f w) →
      ∀ simple, Nonempty (Refined γ δ ε C K simple hi h) := by
  obtain ⟨r,C,hr,hC,solve,hs⟩ := WaveEvent.exists_solver H.gas hK
  obtain ⟨a,ha,hgap⟩ := lax_gap H.gas
  have hD := H.lip.1
  have hε := H.small
  let L := D+1+3*D
  have hL : 0 < L := by unfold L; positivity
  refine ⟨min r (min a (min ε (min (D*ε/L) ((1/4)/C)))),C,by positivity,hC,?_⟩
  intro b t δ u w hi h hδ h₀ hm hb hx hy simple
  simp only [le_min_iff] at hb
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hb
  have hL' := (le_div_iff₀' hL).mp h₄
  have hC' := (le_div_iff₀' hC).mp h₅
  have hlm (j : Fin b.m) : size (b.f j) ≤ mass b :=
    Finset.single_le_sum (fun i _ => (sizes (b.f i)).1) (Finset.mem_univ j)
  have hnn := (sizes _).1.trans (hlm u)
  unfold L at hL'
  have hnear : (D+1)*mass b ≤ D*ε := by
    linarith only [hL',mul_nonneg hD.le hnn]
  obtain ⟨c⟩ := choice H (ρ := a) hgap hi h h₀ hδ hC.le hnear h₂ h₃ hC' hx hy
  have hu := h u
  rw [← hi.1] at hu
  have hw := h w
  obtain ⟨E,he⟩ := input_exists hu.2.1 hw.2.2.1 hi.2.2 simple
  obtain ⟨hp,_,hl,hr',_⟩ := he.data hu hw
  have hl' := hl.trans_le (hlm u)
  have hr'' := hr'.trans_le (hlm w)
  let A := solve (b.p u.val) E
  have hsolve : WaveEvent.Solves γ C (b.p u.val) E A :=
    hs _ hp _ (hl'.trans h₁) (hr''.trans h₁)
  have hc : E.charge A ≤ mass b := hsolve.2.2.2.trans
    ((mul_le_of_le_one_left E.sizes.2 ((mul_le_mul_of_nonneg_left hl' hC.le).trans
      (by linarith only [hC']))).trans hr'')
  have htotal : |A.1.1|+|A.1.2.1|+|A.1.2.2| ≤ 3*mass b := by
    linarith only [output_mass hsolve,hl',hr'',hc,norm_nonneg A.2]
  let B := (D+1)*mass b/D
  have hB : 0 ≤ B := by unfold B; positivity
  have he' : D*B = (D+1)*mass b := mul_div_cancel₀ _ hD.ne'
  have hbound : B + (|A.1.1|+|A.1.2.1|+|A.1.2.2|) ≤ ε := by
    apply le_of_mul_le_mul_left _ hD
    linarith only [hL',he',mul_le_mul_of_nonneg_left htotal hD.le]
  exact install H hδ hi h hm hC.le c he hsolve hB
    ((row_bound H h h₀ u).trans_eq he'.symm) hbound

theorem thin_traced {G : FrontHistory} {ι : Type} [Fintype ι] [DecidableEq ι]
    {X S : ℝ} {m : ℕ} (H : Run G ι γ X δ C S K m)
    (h : Traced H l) : Thin δ l := by
  rintro ⟨p,i,x,he,hi,hx⟩
  have ht := (h p i x he hx hi).half
  simpa [he,size,SliceFront.physicalMass,SliceFront.extra,abs_of_pos hx] using ht


namespace Refined
variable (e : Refined γ δ ε C K simple hi h)

/-- If no positive fraction reaches the slot, its entire positive
acoustic strength starts below the quarter-mesh threshold. -/
theorem created (j : Fin (splice hi h e.U.F).w) (hp : Positive (e.d.localFront j))
    (hl : j.val = (splice hi h e.U.F).left → e.T.l = 0)
    (hr : j.val = (splice hi h e.U.F).right → e.T.r = 0) :
    size (e.d.localFront j) ≤ δ/4 := by
  rcases e.origin j hp with hn|⟨he,_⟩|⟨he,_⟩
  · exact hn
  · exact False.elim (he.2.1.ne' (hl he.1))
  exact False.elim (he.2.1.ne' (hr he.1))

/-- A large step must have a unique continuing input. No condition
on the birth or death of the other labels is used. -/
theorem unique_source (j : Fin (splice hi h e.U.F).w)
    (hp : Positive (e.d.localFront j)) (hz : δ/4 < size (e.d.localFront j)) :
    let left := Link (b.f u) (e.d.localFront j) e.T.l (splice hi h e.U.F).left j.val
    let right := Link (b.f w) (e.d.localFront j) e.T.r (splice hi h e.U.F).right j.val
    (left ∧ ¬right ∧ size (e.d.localFront j) ≤ size (b.f u)*(1+C*size (b.f w))) ∨
    (right ∧ ¬left ∧ size (e.d.localFront j) ≤ size (b.f w)*(1+C*size (b.f u))) := by
  intro left right
  have hd (hl : left) (hr : right) : False :=
    no_joint h hi hl.2.2.1 hr.2.2.1 (hl.2.2.2.1.symm.trans hr.2.2.2.1)
  rcases (e.origin j hp).resolve_left hz.not_ge with ⟨hl,hs⟩|⟨hr,hs⟩
  · exact Or.inl ⟨hl,hd hl,hs⟩
  exact Or.inr ⟨hr,fun hl => hd hl hr,hs⟩

theorem mass_bound : mass e.d.row ≤ mass b + e.U.E.charge e.U.A := by
  have he := mass_splice hi h e.d (fun j => (e.steps j).trans (e.U.steps j))
  have hg := output_mass e.U.solve
  have hu := h u
  rw [← hi.1] at hu
  have hdata : Input simple (b.f u) (b.f w) e.U.E := e.U.data
  obtain ⟨_,_,hl,hr,_⟩ := hdata.data hu (h w)
  rw [hl,hr] at hg
  linarith only [he,e.U.fan.mass,hg]

end Refined
end Glass.Refine12

