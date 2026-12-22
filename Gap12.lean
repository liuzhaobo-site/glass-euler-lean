import StartRow12
import Pay12

/-! A strict quarter of each characteristic gap survives the generic
choice of velocities. We also record the version with an additive mesh
error for rows whose speeds have already been fixed. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace Glass.Gap12
open New12 Initial12 Interaction12 Evolution12 Refine12 Respeed12
variable {γ δ ε D C ρ s v t T η S : ℝ} {K : Set Point} {b : SlabData}
  {p q : Point} {f : SliceFront}

def center (γ : ℝ) (f : SliceFront) (s : ℝ) :=
  match f with
  | .auxiliary _ => s
  | .wave a i d => if i = 1 ∨ 0 ≤ d then s else rowShockSpeed γ i d a

theorem center_keep (hn : shock f = none) : center γ f s = s := by
  cases f with
  | auxiliary e => rfl
  | wave a i d =>
    simp only [shock] at hn
    split at hn
    · rename_i h
      exact ite_eq_left h
    contradiction

def sign (d : Bool) : ℝ := if d then 1 else -1

def Inside (γ : ℝ) (f : SliceFront) (p q : Point) (s : ℝ) :=
  ∀ d : Bool, shock f = some d →
    sign d * sound γ q + |sound γ p - sound γ q|/4 < s ∧
    s < sign d * sound γ p - |sound γ p - sound γ q|/4

def Sharp (γ : ℝ) (b : SlabData) : Prop :=
  ∀ i, Inside γ (b.f i) (b.p i.val) (b.p (i.val+1)) (b.s i)

theorem radius (hg : 1 < γ) : ∃ ρ, 0 < ρ ∧ Gap γ ρ := lax_gap hg

theorem center_inside (hg : Gap γ ρ) (h : f.OnRow γ δ S K p q s) (hz : size f ≤ ρ) :
    Inside γ f p q (center γ f s) := by
  intro d hd
  cases f with
  | auxiliary e => simp [shock] at hd
  | wave a i x =>
    obtain ⟨ha,hq,_⟩ := h
    subst a
    have hn : ¬(i = 1 ∨ 0 ≤ x) := by
      intro h'
      simp [shock,h'] at hd
    have hx := lt_of_not_ge (not_or.mp hn).2
    have hb : -x ≤ ρ := by
      simpa [size,SliceFront.physicalMass,SliceFront.extra,abs_of_neg hx] using hz
    rw [center,ite_eq_right hn]
    fin_cases i
    · have hg' := hg p.1 p.2.2 (-x) (neg_pos.mpr hx) hb
      have hq₁ : q.1 = p.1+ -x := by simp [hq,spaceWave,sub_eq_add_neg]
      have hq₂ : q.2.2 = p.2.2+jump γ (-x) := by
        simp [hq,spaceWave,max_eq_left (neg_pos.mpr hx).le]
      dsimp only at hg'
      have he : d = false := by simpa [shock,hx.not_ge] using hd.symm
      rw [he]
      simp [sign,sound,hq₁,hq₂,rowShockSpeed]
      rw [abs_of_neg (sub_neg.mpr hg'.1)]
      constructor <;> linarith only [hg'.2.1,hg'.2.2]
    · exact (hn (Or.inl rfl)).elim
    · have hg' := hg q.1 q.2.2 (-x) (neg_pos.mpr hx) hb
      have hq₁ : q.1+ -x = p.1 := by simp [hq,spaceWave]
      have hq₂ : q.2.2+jump γ (-x) = p.2.2 := by
        simp [hq,spaceWave,max_eq_left (neg_pos.mpr hx).le]
      dsimp only at hg'
      rw [hq₁,hq₂] at hg'
      have he : d = true := by simpa [shock,hx.not_ge] using hd.symm
      have hv : rowShockSpeed γ 2 x p = acousticC γ q.1 q.2.2 * chi γ (-x) := by rw [hq]; rfl
      rw [he]
      erw [hv]
      simp [sign,sound]
      rw [abs_of_pos (sub_pos.mpr hg'.1)]
      constructor <;> linarith only [hg'.2.1,hg'.2.2]

theorem center_close (hd : 0 < δ) (h : f.OnRow γ δ S K p q s) :
    |s-center γ f s| ≤ δ := by
  cases f with
  | auxiliary e => simpa [center] using hd.le
  | wave a i x =>
    obtain ⟨ha,_,_,_,_,ha'⟩ := h
    rw [center,ha]
    split
    · simpa using hd.le
    rename_i hn
    rw [ite_eq_left (Or.inl (le_of_not_ge (not_or.mp hn).2) : x ≤ 0 ∨ i = 1)] at ha'
    exact ha'

theorem with_error (hg : Gap γ ρ) (hd : 0 < δ)
    (h : f.OnRow γ δ S K p q s) (hz : size f ≤ ρ) (d : Bool) (he : shock f = some d) :
    sign d * sound γ q + |sound γ p - sound γ q|/4 - δ < s ∧
    s < sign d * sound γ p - |sound γ p - sound γ q|/4 + δ := by
  obtain ⟨hl,hr⟩ := center_inside hg h hz d he
  obtain ⟨ha,hb⟩ := abs_le.mp (center_close hd h)
  constructor <;> linarith only [hl,hr,ha,hb]

/-- A uniform additive version is available directly on an arbitrary
existing Run. Integrating the additive term costs only δ times duration. -/
theorem run_error {G : FrontHistory} {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : ℝ} {m : ℕ} (r : Run G ι γ X δ C S K m) (hg : Gap γ ρ)
    (hd : 0 < δ) (hs : r.total ≤ ρ) (k : ℕ) (hk : k ≤ G.N)
    (j : Fin (G.b k).m) (d : Bool) (he : shock ((G.b k).f j) = some d) :
    let p := (G.b k).p j.val
    let q := (G.b k).p (j.val+1)
    sign d * sound γ q + |sound γ p - sound γ q|/4 - δ < (G.b k).s j ∧
    (G.b k).s j < sign d * sound γ p - |sound γ p - sound γ q|/4 + δ := by
  apply with_error hg hd (r.accuracy k hk j) _ d he
  exact (Finset.single_le_sum (f := fun i => size ((G.b k).f i)) (fun _ _ => (sizes _).1)
    (Finset.mem_univ j)).trans ((r.mass_bounds k hk).1.trans hs)

theorem center_legal (H : Box γ D ε K) (hd : 0 < δ) (h : Legal γ δ K f p q s)
    (hp : p ∈ closedBall (base γ) (D*ε)) (hq : q ∈ closedBall (base γ) (D*ε))
    (hz : size f ≤ ε) : Legal γ δ K f p q (center γ f s) := by
  cases f with
  | auxiliary e => exact h
  | wave a j x =>
    obtain ⟨ha,hq',ha'⟩ := h.1
    subst a
    rw [center]
    split
    · exact h
    rename_i hn
    have hx := lt_of_not_ge (not_or.mp hn).2
    have he : |x| ≤ ε := by simpa [size,SliceFront.physicalMass,SliceFront.extra] using hz
    have hl := abs_le.mp (H.band p hp (-x) (by rwa [abs_neg]))
    have hr := abs_le.mp (H.band q hq (-x) (by rwa [abs_neg]))
    have hu : FrontAccuracy γ δ K p j x (rowShockSpeed γ j x p) := by
      refine ⟨ha'.1,ha'.2.1,ha'.2.2.1,?_⟩
      simpa only [ite_eq_left (Or.inl hx.le : x ≤ 0 ∨ j = 1),sub_self,abs_zero] using hd.le
    refine ⟨⟨rfl,hq',hu⟩,?_,?_,h.2.2.2⟩
    all_goals
      fin_cases j
      · simp [Motion,SignedMotion,SliceFront.Moves,family,rowShockSpeed,-abs_mul,abs_le,Range]
        repeat' first | constructor | linarith only [hl]
      · exact (hn (Or.inl rfl)).elim
      · have eq : rowShockSpeed γ 2 x p = acousticC γ q.1 q.2.2 * chi γ (-x) := by rw [hq']; rfl
        simp [Motion,SignedMotion,SliceFront.Moves,family,eq,-abs_mul,abs_le,Range]
        repeat' first | constructor | linarith only [hr]


/-- Generic perturbations preserve an already strict quarter gap, even
when two different shocks have very different strengths. -/
theorem fly_sharp (H : Box γ D ε K) (hd : 0 < δ) (hη : 0 < η)
    (h : RowOK γ δ K b) (h₀ : b.p 0 = base γ) (hm : (D+1)*mass b ≤ D*ε)
    (ht : t < T) (hpos : Monotone (slabPos b t)) (ho : Ordered b t)
    (hg : Sharp γ b) :
    ∃ v r, Flight γ δ η K b t T v r ∧ Sharp γ (restart b t v) := by
  let P := fun v : Fin b.m → ℝ => Sharp γ (restart b t v)
  have hopen : ∀ᶠ v in 𝓝 b.s, P v := by
    unfold P Sharp Inside
    refine eventually_all.mpr fun i : Fin b.m => eventually_all.mpr fun d : Bool => ?_
    by_cases he : shock (b.f i) = some d
    · have hh := hg i d he
      have hn := ((continuous_apply i).tendsto b.s).eventually (Ioo_mem_nhds hh.1 hh.2)
      filter_upwards [hn] with v hv
      exact fun _ => hv
    exact Eventually.of_forall fun _ hv => (he hv).elim
  obtain ⟨ξ,hξ,hw⟩ := speed_window b.s hopen hη
  obtain ⟨v,r,hv⟩ := fly H hd hξ h h₀ hm ht hpos ho
  obtain ⟨hsharp,hclose,_⟩ := hw v hv.close
  exact ⟨v,r,⟨hv.legal,hv.fixed,hclose,hv.ordered,hv.start,hv.duration,hv.deadline,
    hv.clear,hv.finish,hv.stop⟩,hsharp⟩

/-- At a shared position, two already separating fronts of the same
family are fan steps. No condition is imposed on a pair still to collide. -/
def Clean (b : SlabData) (t : ℝ) :=
  ∀ i j, i < j → slabPos b t i = slabPos b t j → b.s i < b.s j →
    family (b.f i) = family (b.f j) → shock (b.f i) = none ∧ shock (b.f j) = none

theorem clean_strict (h : StrictMono (slabPos b t)) : Clean b t :=
  fun _ _ hij he => ((h hij).ne he).elim

theorem clean_stop (h : Stops b t) : Clean b t :=
  fun i j hij he hs => (hs.not_ge (h.2.2 i j hij he).2.2.le).elim

def centers (γ : ℝ) (b : SlabData) (i : Fin b.m) := center γ (b.f i) (b.s i)

theorem calibrate (H : Box γ D ε K) (hg : Gap γ ρ) (hd : 0 < δ)
    (h : RowOK γ δ K b) (h₀ : b.p 0 = base γ) (hm : (D+1)*mass b ≤ D*ε)
    (hρ : mass b ≤ ρ) (ho : Ordered b t) (hc : Clean b t) :
    let a := restart b t (centers γ b)
    RowOK γ δ K a ∧ Sharp γ a ∧ Ordered a t := by
  have bound (i : Fin b.m) : size (b.f i) ≤ mass b :=
    Finset.single_le_sum (f := fun j => size (b.f j)) (fun _ _ => (sizes _).1)
      (Finset.mem_univ i)
  have hnn : 0 ≤ mass b := Finset.sum_nonneg fun _ _ => (sizes _).1
  have hm' : mass b ≤ ε := le_of_mul_le_mul_left (by linarith only [hm,hnn]) H.lip.1
  have hok : RowOK γ δ K (restart b t (centers γ b)) :=
    fun i => center_legal H hd (h i) (all_near H h h₀ hm _ i.isLt.le)
      (all_near H h h₀ hm _ i.isLt) ((bound i).trans hm')
  refine ⟨hok,fun i => center_inside hg (h i).1 ((bound i).trans hρ),?_⟩
  intro i j hij he
  rw [restart_eq] at he
  have hs := ho i j hij he
  rcases lt_trichotomy (family (b.f i)) (family (b.f j)) with hf|hf|hf
  · exact (hok i).2.2.1.lt (hok j).2.2.1 hf
  · obtain ⟨hi,hj⟩ := hc i j hij he hs hf
    change center γ (b.f i) (b.s i) < center γ (b.f j) (b.s j)
    rwa [center_keep hi,center_keep hj]
  exact (hs.not_ge ((h j).2.2.1.lt (h i).2.2.1 hf).le).elim

theorem relaunch (H : Box γ D ε K) (hg : Gap γ ρ) (hd : 0 < δ) (hη : 0 < η)
    (h : RowOK γ δ K b) (h₀ : b.p 0 = base γ) (hm : (D+1)*mass b ≤ D*ε)
    (hρ : mass b ≤ ρ) (ht : t < T) (hpos : Monotone (slabPos b t))
    (ho : Ordered b t) (hc : Clean b t) :
    ∃ (v : Fin b.m → ℝ) (r : ℝ), RowOK γ δ K (restart b t v) ∧
      Sharp γ (restart b t v) ∧ (∀ i, |v i-b.s i| < η+δ) ∧ t < r ∧ r ≤ T ∧
      Monotone (slabPos (restart b t v) r) ∧
      (∀ x ∈ Ioo t r, StrictMono (slabPos (restart b t v) x)) ∧
      Binary (restart b t v) r ∧ Clean (restart b t v) r ∧
      (r < T → ∃ i j, Incident (restart b t v) r i j) := by
  obtain ⟨hok,hs,ho'⟩ := calibrate H hg hd h h₀ hm hρ ho hc
  have hm' : Monotone (slabPos (restart b t (centers γ b)) t) := by rwa [restart_eq]
  obtain ⟨v,r,hv,hg'⟩ := fly_sharp H hd hη hok h₀ hm
    (show t < T+1 by linarith) hm' ho' hs
  have hreset : restart (restart b t (centers γ b)) t v = restart b t v := by
    unfold restart
    congr 1
    funext i
    simp only [slabPos]
    ring
  have hclose (i : Fin b.m) : |v i-b.s i| < η+δ :=
    (abs_sub_le _ _ _).trans_lt (add_lt_add_of_lt_of_le (hv.close i) (by
      rw [abs_sub_comm]
      exact center_close hd (h i).1))
  have hlegal := hv.legal
  have hh := hv.clear
  rw [hreset] at hlegal hg' hh
  rcases le_or_gt r T with hr|hr
  · have hstop := hv.stop.resolve_left (by linarith)
    rw [hreset] at hstop
    exact ⟨v,r,hlegal,hg',hclose,hv.duration,hr,hstop.1,hh,binary_stop hstop,
      clean_stop hstop,fun _ => hstop.2.1⟩
  have hst := hh T ⟨ht,hr⟩
  exact ⟨v,T,hlegal,hg',hclose,ht,le_rfl,hst.monotone,
    fun x hx => hh x ⟨hx.1,hx.2.trans hr⟩,NextRow12.binary_strict hst,clean_strict hst,
    fun hn => (lt_irrefl _ hn).elim⟩


private theorem inside_fan {A : WaveEvent.Result} {F : Fan} (hd : 0 < δ)
    (h : F.Realizes γ δ K p A) {i j : ℕ} (hi : i < F.row.n) (hj : j < F.row.n)
    (hne : i ≠ j) (he : family (F.row.f i) = family (F.row.f j)) :
    shock (F.row.f i) = none := by
  rcases h.place i hi with ⟨a,k,hk,hki,ha⟩|⟨_,hf⟩
  · rcases h.place j hj with ⟨d,l,hl,hlj,hb⟩|⟨_,hf⟩
    · have had : a.castSucc = d.castSucc := ha.symm.trans (he.trans hb)
      have had' : a = d := Fin.ext (congrArg (fun x : Fin 4 => x.val) had)
      subst d
      have hpos : 0 < waveComponent a A.1 := by
        by_contra! hn
        have hu := h.unsplit a (Or.inl (hn.trans hd.le))
        omega
      rw [hki,(F.block_at a.castSucc hk).2]
      fin_cases a
      · obtain ⟨x,hx,hp,_⟩ := h.left.members k hk
        change shock (F.l.f k) = none
        rw [hx]
        simp [shock,(hp.mpr hpos).le]
      · obtain ⟨x,hx,_⟩ := h.center.members k hk
        change shock (F.c.f k) = none
        rw [hx]
        simp [shock]
      obtain ⟨x,hx,hp,_⟩ := h.right.members k hk
      change shock (F.r.f k) = none
      rw [hx]
      simp [shock,(hp.mpr hpos).le]
    rw [hf,ha] at he
    change a.castSucc = (3 : Fin 4) at he
    fin_cases a <;> simp at he
  rw [hf]
  rfl

variable {σ : Splice}
private theorem outside {z : ℝ} (d : Replace b t σ) (hs : d.LocalSpeeds)
    (hz : z ≠ d.x σ.k) (i : Fin d.row.m) (hi : slabPos d.row t i = z) :
    ∃ j : Fin b.m, slabPos b t j = z ∧ b.s j = d.row.s i ∧ b.f j = d.row.f i ∧
      ((i.val < σ.k ∧ j.val = i.val) ∨ (σ.k+σ.w ≤ i.val ∧ j.val = i.val-σ.w+2)) := by
  obtain ⟨j,hj,hv,hk⟩ := d.outside hs hz i hi
  refine ⟨j,hj,hv,?_,hk⟩
  change _ = d.front' i
  unfold Replace.front'
  rcases hk with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [dite_eq_left h₁]
    exact congrArg b.f (Fin.ext h₂)
  rw [dite_eq_right (by omega),dite_eq_right h₁.not_gt]
  exact congrArg b.f (Fin.ext h₂)

private theorem inside (d : Replace b t σ) (his : d.Isolated)
    (i : Fin d.row.m) (hi : slabPos d.row t i = d.x σ.k) :
    ∃ k : Fin σ.w, i.val = σ.k+k.val ∧ d.row.f i = d.localFront k := by
  have hr := d.room
  have hb : i.val < b.m-2+σ.w := i.isLt
  rw [d.pos] at hi
  unfold Replace.coord' at hi
  split at hi
  · rename_i he
    have h := his ⟨i.val,by omega⟩ ((d.coord _).trans hi)
    simp only at h
    omega
  rename_i he
  split at hi
  · rename_i he'
    refine ⟨⟨i.val-σ.k,by omega⟩,by dsimp; omega,?_⟩
    change d.front' i = _
    unfold Replace.front'
    rw [dite_eq_right he,dite_eq_left he']
  have h := his ⟨i.val-σ.w+2,by omega⟩ ((d.coord _).trans hi)
  simp only at h
  omega

variable {u w : Fin b.m} {hi : Incident b t u w} {h : RowOK γ δ K b} {flag : Bool}
  {e : Refined γ δ ε C K flag hi h}

theorem Clean.replace (hc : Clean b t) (hb : Binary b t)
    (e : Refined γ δ ε C K flag hi h) (hd : 0 < δ) : Clean e.d.row t := by
  intro i j hij he hv hf
  have his := hb.isolate hi e.d rfl
  by_cases hz : slabPos e.d.row t j = e.d.x (splice hi h e.U.F).k
  · obtain ⟨k,hk,hf₁⟩ := inside e.d his i (he.trans hz)
    obtain ⟨l,hl,hf₂⟩ := inside e.d his j hz
    have hδ : 0 < e.c.mesh := (by positivity : 0 < δ/4).trans_le e.c.bounds.1
    have hne : k.val ≠ l.val := by change i.val < j.val at hij; omega
    have h₁ := hf₁.trans ((e.steps k).trans (e.U.steps k))
    have h₂ := hf₂.trans ((e.steps l).trans (e.U.steps l))
    rw [h₁,h₂] at hf ⊢
    exact ⟨inside_fan hδ e.U.fan k.isLt l.isLt hne hf,
      inside_fan hδ e.U.fan l.isLt k.isLt hne.symm hf.symm⟩
  obtain ⟨l,hl,sl,fl,il⟩ := outside e.d e.free hz i he
  obtain ⟨r,hr,sr,fr,jr⟩ := outside e.d e.free hz j rfl
  have hlr : l < r := by
    change i.val < j.val at hij
    change l.val < r.val
    rcases il with h|h <;> rcases jr with a|a <;> omega
  rw [← fl,← fr] at hf ⊢
  exact hc l r hlr (hl.trans hr.symm) (by rwa [sl,sr]) hf


/-- A refinement can be followed by a legal successor with strict (4.3)
on every positive-duration slab. The extra face invariant is automatic
after a flight and survives all zero-time replacements. -/
theorem successor (e : Refined γ δ ε C K flag hi h)
    (H : Box γ D ε K) (hg : Gap γ ρ) (hd : 0 < δ)
    (h₀ : b.p 0 = base γ) (htail : b.p b.m = b.p 0) (hC : C*mass b ≤ 1)
    (hmass : (D+1)*(2*mass b) ≤ D*ε) (hρ : 2*mass b ≤ ρ)
    (ht : t < T) (hb : Binary b t) (hc : Clean b t) :
    ∃ c r, e.Successor T c r ∧ Clean c r ∧ (t < r → Sharp γ c) := by
  have hm : (D+1)*mass e.d.row ≤ D*ε :=
    (mul_le_mul_of_nonneg_left (e.mass_twice hC)
      (add_nonneg H.lip.1.le zero_le_one)).trans hmass
  have tails : e.d.row.p 0 = base γ ∧ e.d.row.p e.d.row.m = e.d.row.p 0 :=
    ⟨e.d.tails.1.trans h₀,e.d.tails.2.trans (htail.trans e.d.tails.1.symm)⟩
  have same (j i : Fin e.d.row.m) (hij : i.val = j.val) :
      family (e.d.row.f j) = family (e.d.row.f i) ∧
      shock (e.d.row.f j) = shock (e.d.row.f i) := by
    rw [Fin.ext hij]
    exact ⟨rfl,rfl⟩
  have hclean := hc.replace hb e hd
  have hbin := e.binary hb
  rcases hbin.alternative with ho|⟨i,j,hij⟩
  · obtain ⟨v,r,hlegal,hsharp,_,htr,hr,hend,hclear,hbin',hc',hinc⟩ :=
      relaunch H hg hd hd e.next tails.1 hm ((e.mass_twice hC).trans hρ) ht e.d.sorted ho hclean
    refine ⟨restart e.d.row t v,r,?_,hc',fun _ => hsharp⟩
    refine ⟨⟨htr.le,hr⟩,⟨by rw [restart_eq]; exact e.d.sorted,hend⟩,hclear,hbin',hinc,
      (e.d.profile γ).trans (restart_profile γ e.d.row t v).symm,
      ?_,hlegal,tails,Or.inr ⟨v,rfl⟩,rfl,same,?_,e.carries⟩
    · intro i hf
      rw [restart_eq]
      exact e.d.shift_pos i hf
    exact e.follows.reset e.next hlegal rfl same (fun _ _ => rfl)
  exact ⟨e.d.row,t,⟨⟨le_rfl,ht.le⟩,⟨e.d.sorted,e.d.sorted⟩,by simp,
    hbin,fun _ => ⟨i,j,hij⟩,e.d.profile γ,e.d.shift_pos,e.next,tails,
    Or.inl rfl,rfl,same,e.follows,e.carries⟩,hclean,fun ht' => (lt_irrefl _ ht').elim⟩

open StartRow12
theorem launch {X r : ℝ} (hs : Start γ δ X K b r)
    (H : Box γ D ε K) (hg : Gap γ ρ) (hd : 0 < δ)
    (hm : (D+1)*mass b ≤ D*ε) (hρ : mass b ≤ ρ) :
    ∃ c r', Start γ δ X K c r' ∧ Sharp γ c ∧ Clean c r' ∧
      mass c = mass b ∧ acoustic c = acoustic b ∧ slabProfile γ c 0 = slabProfile γ b 0 := by
  have hstart := hs.clear 0 ⟨le_rfl,hs.time⟩
  obtain ⟨v,r',hlegal,hsharp,_,hr,hr',hend,hclear,hbin,hclean,hinc⟩ :=
    relaunch H hg hd hd hs.legal hs.tails.1 hm hρ (by norm_num : (0:ℝ) < 8)
      hs.faces.1 (fun _ _ hij he => ((hstart hij).ne he).elim) (clean_strict hstart)
  refine ⟨restart b 0 v,r',?_,hsharp,hclean,rfl,rfl,restart_profile γ b 0 v⟩
  refine ⟨hr,hr',hlegal,hs.tails,⟨by rw [restart_eq]; exact hs.faces.1,hend⟩,
    hbin,hinc,?_,hs.fine,hs.physical,?_⟩
  · rw [restart_eq]
    exact hs.window
  intro x hx
  rcases hx.1.eq_or_lt with hx'|hx'
  · rwa [← hx',restart_eq]
  exact hclear x ⟨hx',hx.2⟩

end Glass.Gap12

