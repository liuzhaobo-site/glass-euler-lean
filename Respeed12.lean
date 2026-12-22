import Refine12

/-! Legal choices of speed in a finite Euler row. The old speed may be
at either endpoint of a closed accuracy interval. We first find an open
subinterval arbitrarily close to it. Contacts and auxiliary fronts stay
fixed. The resulting flight lasts until a binary stop or the deadline. -/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace Glass.Respeed12
open New12 Initial12 Interaction12 Evolution12 Refine12
variable {γ δ D ε η t T s d l r : ℝ} {K : Set Point} {p q : Point}
  {i : Fin 3} {f : SliceFront} {b : SlabData}

private theorem clip (hlr : l < r) (hs : s ∈ Icc l r) (he : 0 < η) :
    ∃ a c, a < c ∧ ∀ v ∈ Ioo a c, v ∈ Icc l r ∧ |v-s| < η := by
  refine ⟨max l (s-η),min r (s+η),?_,?_⟩
  · exact max_lt (lt_min hlr (hs.1.trans_lt (lt_add_of_pos_right _ he)))
      (lt_min ((sub_lt_self _ he).trans_le hs.2) (by linarith))
  rintro v ⟨hv,hv'⟩
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hv
  obtain ⟨hc,hd⟩ := lt_min_iff.mp hv'
  exact ⟨⟨ha.le,hc.le⟩,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

def low (i : Fin 3) : ℝ := if i = 0 then -(5/4) else 3/4
def high (i : Fin 3) : ℝ := if i = 0 then -(3/4) else 5/4

private theorem bounds {a : Point} (hi : i ≠ 1) (h : Range (family (.wave a i d)) s) :
    s ∈ Icc (low i) (high i) := by
  fin_cases i
  · exact h.1 rfl
  · exact (hi rfl).elim
  exact h.2.2.1 rfl

private theorem motion {a : Point} (hi : i ≠ 1) (hs : s ∈ Icc (low i) (high i)) :
    Motion (.wave a i d) s ∧ Range (family (.wave a i d)) s := by
  fin_cases i
  · simp [Motion,SignedMotion,SliceFront.Moves,family,Range,abs_le,low,high] at hs ⊢
    repeat' first | constructor | linarith
  · exact (hi rfl).elim
  simp [Motion,SignedMotion,SliceFront.Moves,family,Range,abs_le,low,high] at hs ⊢
  repeat' first | constructor | linarith

private theorem band (H : Box γ D ε K) (hi : i ≠ 1)
    (hp : p ∈ closedBall (base γ) (D*ε)) (hq : q ∈ closedBall (base γ) (D*ε))
    (he : q = spaceWave γ i d p) (hd : |d| ≤ ε) :
    rowShockSpeed γ i d p ∈ Icc (low i) (high i) ∧
    fanSpeed γ i p ∈ Icc (low i) (high i) ∧ fanSpeed γ i q ∈ Icc (low i) (high i) := by
  have hx := abs_le.mp (H.band p hp (-d) (by rwa [abs_neg]))
  have hy := abs_le.mp (H.band q hq (-d) (by rwa [abs_neg]))
  have hx' := abs_le.mp (H.band p hp 0 (by rw [abs_zero]; exact H.small.le))
  have hy' := abs_le.mp (H.band q hq 0 (by rw [abs_zero]; exact H.small.le))
  rw [chi_zero,mul_one] at hx' hy'
  fin_cases i
  · simp [rowShockSpeed,fanSpeed,low,high]
    repeat' first | constructor | linarith
  · exact (hi rfl).elim
  have eq : rowShockSpeed γ 2 d p = acousticC γ q.1 q.2.2 * chi γ (-d) := by rw [he]; rfl
  simp [eq,fanSpeed,low,high]
  repeat' first | constructor | linarith

theorem window (H : Box γ D ε K) (hδ : 0 < δ)
    (h : Legal γ δ K f p q s) (hfix : ¬(s = 0 ∨ s = 2))
    (hp : p ∈ closedBall (base γ) (D*ε)) (hq : q ∈ closedBall (base γ) (D*ε))
    (hd : size f ≤ ε) (hη : 0 < η) :
    ∃ a c, a < c ∧ ∀ v ∈ Ioo a c, Legal γ δ K f p q v ∧ |v-s| < η := by
  cases f with
  | auxiliary z => exact (hfix (Or.inr (h.2.2.1.2.2.2 rfl))).elim
  | wave a j x =>
    have hj : j ≠ 1 := by
      rintro rfl
      exact hfix (Or.inl (h.2.2.1.2.1 rfl))
    obtain ⟨ha,he,hp',hq',hx,hacc⟩ := h.1
    have hs := bounds hj h.2.2.1
    have hz : |x| ≤ ε := by simpa [size,SliceFront.physicalMass,SliceFront.extra] using hd
    obtain ⟨hu,hl,hr⟩ := band H hj hp hq he hz
    have build (v : ℝ) (hv : v ∈ Icc (low j) (high j))
        (hv' : FrontAccuracy γ δ K p j x v) : Legal γ δ K (.wave a j x) p q v :=
      ⟨⟨ha,he,hv'⟩,(motion hj hv).1,(motion hj hv).2,h.2.2.2⟩
    by_cases hneg : x ≤ 0 ∨ j = 1
    · rw [ite_eq_left hneg] at hacc
      let u := rowShockSpeed γ j x p
      have hlr : low j < high j := by unfold low high; split <;> norm_num
      have hlt : max (low j) (u-δ) < min (high j) (u+δ) :=
        max_lt (lt_min hlr (hu.1.trans_lt (lt_add_of_pos_right _ hδ)))
          (lt_min ((sub_lt_self _ hδ).trans_le hu.2) (by linarith))
      have hsu : |s-u| ≤ δ := hacc
      have hs' : s ∈ Icc (max (low j) (u-δ)) (min (high j) (u+δ)) :=
        ⟨max_le hs.1 (by linarith [abs_le.mp hsu]),le_min hs.2 (by linarith [abs_le.mp hsu])⟩
      obtain ⟨a,c,hac,hv⟩ := clip hlt hs' hη
      refine ⟨a,c,hac,fun v hv' => ?_⟩
      obtain ⟨⟨h₁,h₂⟩,hvs⟩ := hv v hv'
      obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₁
      obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₂
      refine ⟨build v ⟨h₃,h₅⟩ ⟨hp',hq',hx,?_⟩,hvs⟩
      rw [ite_eq_left hneg]
      change |v-u| ≤ δ
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [ite_eq_right hneg] at hacc
    have hpos := lt_of_not_ge (not_or.mp hneg).1
    obtain ⟨a,c,hac,hv⟩ := clip (positive_speed_lt H.gas (by omega) hpos p : fanSpeed γ j p <
      fanSpeed γ j (spaceWave γ j x p)) (hacc.2.1 hpos) hη
    refine ⟨a,c,hac,fun v hv' => ?_⟩
    obtain ⟨hv'',hvs⟩ := hv v hv'
    rw [he] at hr
    refine ⟨build v ⟨hl.1.trans hv''.1,hv''.2.trans hr.2⟩ ⟨hp',hq',hx,?_⟩,hvs⟩
    rw [ite_eq_right hneg]
    exact ⟨hacc.1,fun _ => hv'',hacc.2.2⟩


def Ordered (b : SlabData) (t : ℝ) :=
  ∀ i j, i < j → slabPos b t i = slabPos b t j → b.s i < b.s j

structure Flight (γ δ η : ℝ) (K : Set Point) (b : SlabData) (t T : ℝ)
    (v : Fin b.m → ℝ) (r : ℝ) : Prop where
  legal : RowOK γ δ K (restart b t v)
  fixed : ∀ i, b.s i = 0 ∨ b.s i = 2 → v i = b.s i
  close : ∀ i, |v i-b.s i| < η
  ordered : ∀ i j, b.s i < b.s j → v i < v j
  start : Monotone (slabPos (restart b t v) t)
  duration : t < r
  deadline : r ≤ T
  clear : ∀ x ∈ Ioo t r, StrictMono (slabPos (restart b t v) x)
  finish : Monotone (slabPos (restart b t v) r)
  stop : r = T ∨ Stops (restart b t v) r

theorem fly (H : Box γ D ε K) (hδ : 0 < δ) (hη : 0 < η)
    (h : RowOK γ δ K b) (h₀ : b.p 0 = base γ) (hm : (D+1)*mass b ≤ D*ε)
    (ht : t < T) (hpos : Monotone (slabPos b t)) (ho : Ordered b t) :
    ∃ v r, Flight γ δ η K b t T v r := by
  classical
  have hD := H.lip.1
  have hmass : 0 ≤ mass b := Finset.sum_nonneg fun i _ => (sizes _).1
  have hbound : mass b ≤ ε := by
    apply le_of_mul_le_mul_left _ hD
    linarith only [hm,hmass]
  obtain ⟨ξ,hξ,stable⟩ := speed_window b.s (P := fun _ => True)
    (Eventually.of_forall fun _ => trivial) hη
  let F := Finset.univ.filter fun i => b.s i = 0 ∨ b.s i = 2
  have fixed (i : Fin b.m) : i ∈ F ↔ b.s i = 0 ∨ b.s i = 2 := by simp [F]
  have intervals (i : Fin b.m) : ∃ a c, a < c ∧ (i ∈ F → (a+c)/2 = b.s i) ∧
      (i ∉ F → ∀ v ∈ Ioo a c, Legal γ δ K (b.f i) (b.p i.val) (b.p (i.val+1)) v ∧
        |v-b.s i| < ξ) := by
    by_cases hf : i ∈ F
    · exact ⟨b.s i - 1,b.s i + 1,by linarith,by intro; ring,fun hi => (hi hf).elim⟩
    have hsize : size (b.f i) ≤ mass b :=
      Finset.single_le_sum (f := fun j => size (b.f j)) (fun _ _ => (sizes _).1)
        (Finset.mem_univ i)
    obtain ⟨a,c,hac,hv⟩ := window H hδ (h i) (mt (fixed i).mpr hf)
      (all_near H h h₀ hm _ i.isLt.le) (all_near H h h₀ hm _ i.isLt)
      (hsize.trans hbound) hξ
    exact ⟨a,c,hac,fun hi => (hf hi).elim,fun _ => hv⟩
  choose a c ok using intervals
  let u := fun i => (a i+c i)/2
  have middle (i : Fin b.m) : u i ∈ Ioo (a i) (c i) := by
    unfold u
    constructor <;> linarith only [(ok i).1]
  let P := fun v : Fin b.m → ℝ => ∀ i, v i ∈ Ioo (a i) (c i)
  have hopen : ∀ᶠ v in 𝓝 u, P v := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).tendsto u).eventually (Ioo_mem_nhds (middle i).1 (middle i).2)
  have spread (v : Fin b.m → ℝ) (hv : P v) (hf : ∀ i ∈ F, v i = u i) :
      (∀ i, |v i-b.s i| < ξ) ∧ RowOK γ δ K (restart b t v) := by
    have aux (i : Fin b.m) : Legal γ δ K (b.f i) (b.p i.val) (b.p (i.val+1)) (v i) ∧
        |v i-b.s i| < ξ := by
      by_cases hi : i ∈ F
      · rw [show v i = b.s i from (hf i hi).trans ((ok i).2.1 hi),sub_self,abs_zero]
        exact ⟨h i,hξ⟩
      exact (ok i).2.2 hi _ (hv i)
    exact ⟨fun i => (aux i).2,fun i => (aux i).1⟩
  have ho' := (stable u (spread u middle (fun _ _ => rfl)).1).2.2
  have hf : ∀ i ∈ F, u i = 0 ∨ u i = 2 := by
    intro i hi
    rw [show u i = b.s i from (ok i).2.1 hi]
    exact (fixed i).mp hi
  obtain ⟨v,r,htr,hr,hv,hfix,_,_,hclear,hend,hstop⟩ := next_stop F u P ht hη hpos
    (fun i j hij he => ho' i j (ho i j hij he)) hf hopen
  obtain ⟨hclose,hlegal⟩ := spread v hv hfix
  obtain ⟨_,hη',hv'⟩ := stable v hclose
  refine ⟨v,r,hlegal,?_,hη',hv',by rw [restart_eq]; exact hpos,htr,hr,hclear,hend,hstop⟩
  intro i hi
  have hx := (fixed i).mpr hi
  exact (hfix i hx).trans ((ok i).2.1 hx)


/-- Every still unresolved site consists of an adjacent colliding pair.
Resolved sites may already contain many outgoing fronts. -/
def Binary (b : SlabData) (t : ℝ) :=
  ∀ z, Tangled b t z → ∀ i j, i < j → slabPos b t i = z → slabPos b t j = z →
    Incident b t i j

theorem binary_stop (h : Stops b t) : Binary b t :=
  fun _ _ i j hij hi hj => h.2.2 i j hij (hi.trans hj.symm)

theorem Binary.alternative (h : Binary b t) :
    Ordered b t ∨ ∃ i j, Incident b t i j := by
  by_cases ho : Ordered b t
  · exact Or.inl ho
  right
  unfold Ordered at ho
  push Not at ho
  obtain ⟨i,j,hij,he,hv⟩ := ho
  exact ⟨i,j,h _ ⟨i,j,hij,he,rfl,hv⟩ i j hij he rfl⟩

variable {σ : Splice} {u w : Fin b.m}

theorem Binary.isolate (h : Binary b t) (hi : Incident b t u w)
    (d : Replace b t σ) (hk : σ.k = u.val) : d.Isolated := by
  have hu : slabPos b t u = d.x σ.k := (d.coord u).trans (congrArg d.x hk.symm)
  have hw := hi.2.1.symm.trans hu
  have huw : u < w := by change u.val < w.val; rw [hi.1]; omega
  have hz : Tangled b t (d.x σ.k) := ⟨u,w,huw,hu,hw,hi.2.2.le⟩
  intro i he
  rcases lt_trichotomy i u with h₁|rfl|h₁
  · have hh := (h _ hz i w (h₁.trans huw) he hw).1
    change i.val < u.val at h₁
    have := hi.1
    omega
  · exact Or.inl hk.symm
  have hh := (h _ hz u i h₁ hu he).1
  exact Or.inr (hh.trans (congrArg (· + 1) hk.symm))

theorem Binary.replace (h : Binary b t) (d : Replace b t σ) (hi : d.Isolated)
    (hs : d.LocalSpeeds) : Binary d.row t := by
  intro z hz i j hij h₁ h₂
  obtain ⟨hne,ht⟩ := d.fewer hi hs hz
  obtain ⟨l,hl,sl,il⟩ := d.outside hs hne i h₁
  obtain ⟨r,hr,sr,jr⟩ := d.outside hs hne j h₂
  change i.val < j.val at hij
  have hlr : l < r := by
    change l.val < r.val
    rcases il with h|h <;> rcases jr with a|a <;> omega
  have he := h z ht l r hlr hl hr
  refine ⟨?_,h₁.trans h₂.symm,by rw [← sr,← sl]; exact he.2.2⟩
  have := he.1
  rcases il with h|h <;> rcases jr with a|a <;> omega

theorem batch_advance (H : Box γ D ε K) (hδ : 0 < δ) (hη : 0 < η) (ht : t < T)
    (Good : SlabData → Prop) (hb : Good b) (hpos : Monotone (slabPos b t)) (h : Binary b t)
    (valid : ∀ c, Good c → RowOK γ δ K c ∧ c.p 0 = base γ ∧ (D+1)*mass c ≤ D*ε)
    (step : ∀ c, Good c → Monotone (slabPos c t) → Binary c t → ∀ i j, Incident c t i j →
      ∃ (s : Splice) (d : Replace c t s), s.k = i.val ∧ d.LocalSpeeds ∧ Good d.row) :
    ∃ (c : SlabData) (n : ℕ) (v : Fin c.m → ℝ) (r : ℝ),
      n ≤ b.m ∧ Batch t b c n ∧ Good c ∧ Flight γ δ η K c t T v r ∧
      slabProfile γ b t = slabProfile γ (restart c t v) t := by
  have resolve : ∀ c, Good c ∧ Binary c t → Monotone (slabPos c t) →
      ∀ z, Tangled c t z → ∃ (s : Splice) (d : Replace c t s), d.x s.k = z ∧
        d.Isolated ∧ d.LocalSpeeds ∧ Good d.row ∧ Binary d.row t := by
    intro c hc hm z hz
    obtain ⟨i,j,hij,h₁,h₂,hle⟩ := hz
    have hi := hc.2 z ⟨i,j,hij,h₁,h₂,hle⟩ i j hij h₁ h₂
    obtain ⟨s,d,hk,hs,hd⟩ := step c hc.1 hm hc.2 i j hi
    have his := hc.2.isolate hi d hk
    exact ⟨s,d,(congrArg d.x hk).trans ((d.coord i).symm.trans h₁),his,hs,hd,
      hc.2.replace d his hs⟩
  obtain ⟨c,n,hn,chain,hc,hcm,ho⟩ :=
    batch_resolve b t (fun c => Good c ∧ Binary c t) ⟨hb,h⟩ hpos resolve
  obtain ⟨hc',h₀,hm⟩ := valid c hc.1
  obtain ⟨v,r,hv⟩ := fly H hδ hη hc' h₀ hm ht hcm ho
  exact ⟨c,n,v,r,hn,chain,hc.1,hv,(chain.profile γ).trans (restart_profile γ c t v).symm⟩

end Glass.Respeed12


namespace Glass.Refine12.Refined
open New12 Initial12 Interaction12 Evolution12 Respeed12
variable {γ δ ε C t T η D : ℝ} {K : Set Point} {b : SlabData} {u w : Fin b.m}
  {hi : Incident b t u w} {h : RowOK γ δ K b} {simple : Bool}
  (e : Refined γ δ ε C K simple hi h)

theorem binary (hb : Binary b t) : Binary e.d.row t :=
  hb.replace e.d (hb.isolate hi e.d rfl) e.free

theorem flight (H : Box γ D ε K) (hδ : 0 < δ) (hη : 0 < η)
    (h₀ : b.p 0 = base γ) (hm : (D+1)*mass e.d.row ≤ D*ε)
    (ht : t < T) (ho : Ordered e.d.row t) :
    ∃ v r, Flight γ δ η K e.d.row t T v r ∧
      slabProfile γ b t = slabProfile γ (restart e.d.row t v) t ∧
      (∀ i : Fin b.m, (splice hi h e.U.F).fits i.val →
        ∃ j : Fin e.d.row.m, j.val = (splice hi h e.U.F).shift i.val ∧
          slabPos (restart e.d.row t v) t j = slabPos b t i) := by
  obtain ⟨v,r,hv⟩ := fly H hδ hη e.next (e.d.tails.1.trans h₀) hm ht e.d.sorted ho
  refine ⟨v,r,hv,(e.d.profile γ).trans (restart_profile γ e.d.row t v).symm,?_⟩
  intro i hf
  rw [restart_eq]
  exact e.d.shift_pos i hf

/-- After one actual interaction, either another disjoint pair is
waiting at the same time or we can move to a strictly later time. -/
theorem advance (H : Box γ D ε K) (hδ : 0 < δ) (hη : 0 < η)
    (h₀ : b.p 0 = base γ) (hm : (D+1)*mass e.d.row ≤ D*ε)
    (ht : t < T) (hb : Binary b t) :
    Binary e.d.row t ∧
    ((∃ i j, Incident e.d.row t i j ∧ slabPos e.d.row t i ≠ slabPos b t u) ∨
      ∃ v r, Flight γ δ η K e.d.row t T v r ∧
        slabProfile γ b t = slabProfile γ (restart e.d.row t v) t) := by
  have hnew := e.binary hb
  refine ⟨hnew,?_⟩
  rcases hnew.alternative with ho|⟨i,j,hij⟩
  · obtain ⟨v,r,hv,hs,_⟩ := e.flight H hδ hη h₀ hm ht ho
    exact Or.inr ⟨v,r,hv,hs⟩
  left
  refine ⟨i,j,hij,?_⟩
  intro he
  have he' := he.trans (e.d.coord u)
  have hlt : i < j := by change i.val < j.val; rw [hij.1]; omega
  exact e.d.site_resolved (hb.isolate hi e.d rfl) e.free
    ⟨i,j,hlt,he',hij.2.1.symm.trans he',hij.2.2.le⟩

end Glass.Refine12.Refined

