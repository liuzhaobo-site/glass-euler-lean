import Vertex12
import Next.CarrierGain

/-! §5. Entropy histories stopped at time six and translated back
to the observation interval. For a selected subset of physical shocks
we only require the movement and predecessor conditions. In particular
the subset alone need not reconstruct a gas profile. -/
noncomputable section
open Set Finset MeasureTheory Filter
open scoped ENNReal
namespace Glass.EntropyRows

variable {α : Type} [DecidableEq α] {N : ℕ} {L R : ℕ → Finset α}
    {P : EntropyRows} {H : MeetingOrder α N L R} {E : Bool → P.Edge → Finset α}
    {γ A : ℝ}

theorem carried_variation (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hg : 1 < γ) (hA : A ≤ 1/2) (h : P.Carries H E)
    (hm : ∀ d i, P.linkMass d i = ∑ a ∈ E d i, w a)
    (hdir : ∀ d i, 0 < P.linkMass d i →
      if d then P.startX i ≤ P.endX i else P.endX i ≤ P.startX i)
    (s : Finset α) (hs : ∀ d i, ∀ a ∈ E d i, a ∈ s) (ht : ∑ i ∈ s, w i ≤ A) :
    eVariationOn (P.deposited γ) (Set.Ioo 0 1) ≤ ENNReal.ofReal (16*shockCoeff γ*A^3) := by
  obtain ⟨next,hn,ha⟩ := carrier_link h
  let G (d) := P.linkGraph next hn d
  have hd (d : Bool) : ∀ i, 0 < (G d).l i →
      if d then (G d).x i ≤ (G d).x ((G d).dst i) else (G d).x ((G d).dst i) ≤ (G d).x i := by
    rintro (i|i) hi
    · unfold G
      rw [link_end]
      exact hdir d i hi
    exact (lt_irrefl _ hi).elim
  have hb : (G false).births + (G true).births ≤ A := by
    unfold G
    rw [link_births,link_births]
    refine (P.link_cost next w H.born (fun i => i.1.val) s E hw hs hm ?_ ha).trans ht
    intro d i e j heq a hi hj
    obtain ⟨_,_,pi,fi⟩ := h.2.1 d i a hi
    obtain ⟨_,_,pj,fj⟩ := h.2.1 e j a hj
    have hf := fi.symm.trans fj
    refine ⟨?_,edge_ext heq (pi.symm.trans ((congrArg (fun n => H.pos n a) heq).trans pj))⟩
    cases d <;> cases e <;> simp_all only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have hv := retained_cubic hg hA (G false) (G true)
    (by simpa using hd false) (by simpa using hd true) hb
  have he : P.deposited γ = fun y => (G false).gain γ y + (G true).gain γ y :=
    funext (moving_graph_eq (P.link_match next hn) γ)
  rw [he]
  exact (eVariationOn.mono _ (subset_univ _)).trans ((le_add_self).trans hv)

end Glass.EntropyRows

namespace Glass.TrainMesh12.Passage
open New12 Initial12 Evolution12 Interaction12 Walk12 Walk12.Chain
open scoped Classical

variable {γ δ ε C L V η r c b : ℝ} {K : Set Point} {n m k z : ℕ}
  {d : TrainData n c b} {U : Path} {M : ℝ → ℝ}
  (a : Passage d K γ δ ε C L V η r m U M)

/-- Index of the row which reaches the measurement time. -/
structure EndSix (a : Passage d K γ δ ε C L V η r m U M) (z : ℕ) : Prop where
  index : z ≤ a.x.n
  time : 6 ∈ Set.Icc (a.x.t z) (a.x.t (z+1))

theorem six : ∃ z, a.EndSix z := by
  obtain ⟨_,_,he⟩ := a.evolves
  obtain ⟨z,hz,ht⟩ := he.cover 6 ⟨by norm_num,by norm_num⟩
  exact ⟨z,hz,ht⟩

def stop (v : ℕ) := min (a.x.t v) 6
def entry (v : ℕ) (j : Fin (a.x.b v).m) := slabPos (a.x.b v) (a.stop v) j - 3
def exitAt (v : ℕ) (j : Fin (a.x.b v).m) := slabPos (a.x.b v) (a.stop (v+1)) j - 3

def ledger (z : ℕ) : EntropyRows where
  N := z+1
  t := a.stop
  m := fun v => (a.x.b v).m
  x := a.entry
  y := a.exitAt
  f := fun v => (a.x.b v).f
  S := fun v y => entropy γ (U (a.stop v) (y+3)) - entropy γ (reference γ)

theorem stop_left (hz : a.EndSix z) {v} (hv : v ≤ z) : a.stop v = a.x.t v :=
  min_eq_left ((a.p.walk.time_mono hv (hz.index.trans (Nat.le_succ _))).trans hz.time.1)

theorem stop_mono {v} (hv : v ≤ a.x.n) : a.stop v ≤ a.stop (v+1) :=
  min_le_min (a.p.walk.rows v hv).time le_rfl

theorem trace_at (hg : 1 < γ) {v} (hv : v ≤ a.x.n) {t : ℝ}
    (ht : t ∈ Set.Icc (a.x.t v) (a.x.t (v+1))) (y : ℝ) :
    entropy γ (U t (y+3)) - entropy γ (reference γ) =
      entropyTail γ (fun j => slabPos (a.x.b v) t j - 3) (a.x.b v).f y := by
  obtain ⟨_,_,he⟩ := a.evolves
  obtain ⟨h,hf,_,_,hp,ht',_⟩ := he.2.2.2.2 v hv
  obtain ⟨hm,hu⟩ := h t ht
  rw [hu,← hp,← ((slab_sound hg hm hf ht').2 (y+3)).2]
  unfold entropyTail leftTailSum
  apply sum_congr rfl
  intro j _
  simp [Chain.G]
  rfl

theorem ledger_valid (hg : 1 < γ) (hz : a.EndSix z) :
    (a.ledger z).Valid γ 8 2 a.p.run.aux := by
  obtain ⟨_,_,he⟩ := a.evolves
  have hf (v) (hv : v < z+1) (j : Fin (a.x.b v).m) :
      ((a.x.b v).f j).Moves (a.entry v j) (a.exitAt v j) ∧
      |a.entry v j-a.exitAt v j| ≤ 2*(a.stop (v+1)-a.stop v) := by
    have hv' := (Nat.le_of_lt_succ hv).trans hz.index
    obtain ⟨hm,hu⟩ := scaled_flight (a.x.b v) j (by norm_num : (0:ℝ) < 1)
      (a.stop_mono hv') (a.p.run.speed v hv' j).1 (a.p.run.speed v hv' j).2.1
    simp only [div_one] at hu hm
    refine ⟨?_,by simpa only [entry,exitAt,sub_sub_sub_cancel_right] using hu⟩
    unfold entry exitAt
    cases h : (a.x.b v).f j with
    | auxiliary e =>
      rw [h] at hm
      exact sub_le_sub_right hm _
    | wave p i u =>
      rw [h] at hm
      fin_cases i <;> simpa [SliceFront.Moves] using hm
  unfold EntropyRows.Valid
  simp only [ledger]
  refine ⟨?_,?_,fun v hv j => (hf v hv j).1,?_,?_,?_,fun v hv j => (hf v hv j).2⟩
  · intro v hv w hw hl
    exact min_le_min (a.p.walk.time_mono hl ((Set.mem_Iic.mp hw).trans
      (Nat.succ_le_succ hz.index))) le_rfl
  · norm_num [stop,a.p.walk.start,min_eq_right hz.time.2]
  · intro v hv
    exact ae_of_all _ (a.trace_at hg ((Nat.le_of_lt_succ hv).trans hz.index)
      (he.cut hz.index hz.time hv).1)
  · intro v hv
    exact ae_of_all _ (a.trace_at hg ((Nat.le_of_lt_succ hv).trans hz.index)
      (he.cut hz.index hz.time hv).2.1)
  exact fun v hv => (a.p.run.mass_bounds _ ((Nat.le_of_lt_succ hv).trans hz.index)).2

theorem aux_size : a.p.run.aux = (1/2:ℝ)^(m+1)*(2*mass a.a) := by
  unfold Run.aux
  have h : a.p.run.total = 2*mass a.a :=
    (congrArg (fun x : ℝ => 2*x) (a.p.walk.book.track a.p.walk.routing).cohort.stock).trans
      (congrArg (fun x : ℝ => 2*x) a.p.stock)
  rw [h]

theorem ledger_change (hz : a.EndSix z) (y : ℝ) :
    (a.ledger z).changeS y = entropy γ (U 6 (y+3)) - entropy γ (U 0 (y+3)) := by
  simp [EntropyRows.changeS,ledger,stop,a.p.walk.start,min_eq_right hz.time.2]

/-- After time two, right shocks starting to the right of the
observation interval never contribute in it. Before time two only
the actual main slot is removed. -/
def omitSlot (k v : ℕ) (j : Fin (a.x.b v).m) : Prop :=
  if v ≤ k then j.val = a.p.walk.labels.loc v a.mainKey
  else family ((a.x.b v).f j) = 2 ∧ 1 ≤ a.entry v j

def others (k z : ℕ) : EntropyRows :=
  { a.ledger z with
    f := fun v j => if a.omitSlot k v j then .auxiliary 0 else (a.x.b v).f j }

theorem beyond (hη : η ≤ 1/4) (cut : a.x.Cut k) (j : Fin (a.x.b k).m)
    (hj : j.val = a.p.walk.labels.loc k a.mainKey) :
    1 ≤ a.exitAt k j := by
  obtain ⟨l,hl,ho,_,_,_,hp⟩ := a.motion.rows k cut.index cut.time
  obtain rfl : j = l := Fin.ext (hj.trans hl)
  have h : 2 ≤ a.stop (k+1) := le_min cut.stop.le (by norm_num)
  have hv := (a.p.run.speed k cut.index j).2.2.2
    (jump_data (a.p.walk.rows k cut.index).legal j ho).1
  have h0 := (abs_le.mp a.q.front.2.2.2).1
  have h1 := (a.motion.motion.coarse 0 ⟨le_rfl,by norm_num⟩ 2 ⟨by norm_num,le_rfl⟩
    (by norm_num)).1
  rw [a.motion.start,hp 2 ⟨by norm_num,le_rfl⟩ ⟨cut.time,cut.stop.le⟩] at h1
  have hv' : 0 ≤ (a.x.b k).s j := (by norm_num : (0:ℝ) ≤ 3/4).trans hv
  unfold exitAt slabPos
  unfold slabPos at h1 h0
  linarith only [hη,h0,h1,mul_le_mul_of_nonneg_left h hv']

theorem forward {v : ℕ} (hv : v ≤ a.x.n) (j : Fin (a.x.b v).m)
    (hj : family ((a.x.b v).f j) = 2) : a.entry v j ≤ a.exitAt v j := by
  have hn : 0 ≤ (a.x.b v).s j :=
    (by norm_num : (0:ℝ) ≤ 3/4).trans ((a.p.run.speed v hv j).2.2.2 hj)
  unfold entry exitAt slabPos
  linarith only [mul_le_mul_of_nonneg_left (a.stop_mono hv) hn]

abbrev Piece := Cohort.Label a.p.walk.book.Key a.x.n

def tagged (k : ℕ) (d : Bool) (v : ℕ) (j : Fin (a.x.b v).m) : Finset a.Piece :=
  if a.omitSlot k v j then ∅ else a.p.run.selected d v j

theorem tagged_mem {e : Bool} {v} {j : Fin (a.x.b v).m} {i : a.Piece} :
    i ∈ a.tagged k e v j ↔ ¬ a.omitSlot k v j ∧ i ∈ a.p.run.selected e v j := by
  unfold tagged
  split <;> simp_all

theorem previous (hη : η ≤ 1/4) (cut : a.x.Cut k) {v} (hv : v < a.x.n) (h6 : a.x.t (v+1) ≤ 6)
    {e : Bool} {j : Fin (a.x.b (v+1)).m} {i : a.Piece}
    (hi : i ∈ a.tagged k e (v+1) j) (hb : a.p.run.tr.birth i ≠ v+1) :
    ∃ l : Fin (a.x.b v).m,
      slabPos (a.x.b v) (a.x.t (v+1)) l = slabPos (a.x.b (v+1)) (a.x.t (v+1)) j ∧
      i ∈ a.tagged k e v l := by
  obtain ⟨hn,hi⟩ := (a.tagged_mem).mp hi
  obtain ⟨l,hl,hi'⟩ := a.p.run.shock_labels.2.2 e v hv j i hi hb
  refine ⟨l,hl,a.tagged_mem.mpr ⟨?_,hi'⟩⟩
  obtain ⟨hb₀,_,hpos⟩ := a.p.walk.labels.cohort.present (mem_filter.mp hi').1
  have hpos' := (a.p.walk.labels.cohort.present (mem_filter.mp hi).1).2.2
  have hp : a.p.walk.labels.loc v i.1 = l.val := hpos
  have hp' : a.p.walk.labels.loc (v+1) i.1 = j.val := hpos'
  intro hx
  apply hn
  change a.omitSlot k v l at hx
  unfold omitSlot at hx ⊢
  by_cases hv' : v+1 ≤ k
  · rw [ite_eq_left (Nat.le_of_succ_le hv')] at hx
    rw [ite_eq_left hv']
    exact hp'.symm.trans (a.p.walk.same_later (Nat.le_succ v) hb₀
      (a.motion.alive.1.trans_le (Nat.zero_le _)) (hp.trans hx))
  rw [ite_eq_right hv']
  have hfl : family ((a.x.b v).f l) = 2 ∧ 1 ≤ a.exitAt v l := by
    rcases le_or_gt v k with h|h
    · obtain rfl : v = k := by omega
      rw [ite_eq_left le_rfl] at hx
      obtain ⟨u,hu,ho,_⟩ := a.motion.rows v cut.index cut.time
      have he : l = u := Fin.ext (hx.trans hu)
      exact ⟨by rw [he]; exact (jump_data (a.p.walk.rows v cut.index).legal _ ho).1,
        a.beyond hη cut _ hx⟩
    rw [ite_eq_right h.not_ge] at hx
    exact ⟨hx.1,hx.2.trans (a.forward hv.le _ hx.1)⟩
  have hf := a.p.run.aligned _ hv.le l i hb₀
    (a.p.run.mem_occ.mp (mem_filter.mp hi').1).2.1 (a.p.run.mem_occ.mp (mem_filter.mp hi').1).2.2
  obtain ⟨h₀,h₁,h₂⟩ := a.p.run.mem_occ.mp (mem_filter.mp hi).1
  refine ⟨(a.p.run.aligned _ hv j i h₀ h₁ h₂).1.symm.trans (hf.1.trans hfl.1),?_⟩
  have he := hfl.2
  unfold exitAt stop at he
  unfold entry stop
  change slabPos (a.x.b v) (a.x.t (v+1)) l =
    slabPos (a.x.b (v+1)) (a.x.t (v+1)) j at hl
  rw [min_eq_left h6,hl] at he
  rwa [min_eq_left h6]



def pool (i : a.p.walk.book.Key) :=
  a.p.walk.labels.birth i ≠ 0 ∨
    (a.p.walk.labels.sign i ≠ none ∧ i ≠ a.mainKey)

theorem pool_bound
    (hearly : (∑ i : Fin (a.x.b 0).m with slabPos (a.x.b 0) 0 i ≤ 1/2 ∧
      family ((a.x.b 0).f i) = 2 ∧ shock ((a.x.b 0).f i) = some true,
      size ((a.x.b 0).f i)) ≤ V) :
    (∑ i with a.pool i, a.p.walk.labels.amount i) ≤
      (4*L*b^2+V) + V + (L*b^2+2*∑ i,d.w i+V) + smallCost C (a.x.b 0) := by
  let P (i : a.p.walk.book.Key) := a.p.walk.labels.sign i ≠ none ∧ i ≠ a.mainKey
  have old : (∑ i with a.p.walk.labels.birth i = 0 ∧ P i, a.p.walk.labels.amount i) ≤
      (4*L*b^2+V) + V + (L*b^2+2*∑ i,d.w i+V) := by
    rw [a.p.walk.sum_initial P a.p.walk.labels.amount]
    refine le_trans ?_ (add_le_add (add_le_add a.q.small hearly) a.q.extra)
    rw [noise,rest,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    let f := (a.x.b 0).f j
    have hn := (sizes f).1
    have hh : a.p.walk.labels.sign (a.p.walk.key j) = shock f := by
      unfold Transfers.sign
      rw [(a.p.walk.key_data _).1,(a.p.walk.key_data _).2]
      change mark (a.x.b 0) j.val = _
      simp [mark,f]
    rw [(a.p.walk.launch _).1]
    by_cases hp : P (a.p.walk.key j)
    · have hj : j ≠ a.q.main := fun e => hp.2 (by rw [e])
      have htag : shock f ≠ none := hh ▸ hp.1
      have hcase : family f ≠ 2 ∨ shock f = some true := by
        by_cases he : family f = 2
        · right
          cases ht : shock f with
          | none => contradiction
          | some z =>
            have hh' := (shock_family ht).symm.trans he
            cases z <;> simp at hh' ⊢
        exact Or.inl he
      rw [ite_eq_left hp]
      dsimp [f] at hn hcase
      split_ifs <;> first | linarith only [hn] | grind
    rw [ite_eq_right hp]
    dsimp [f] at hn
    split_ifs <;> linarith only [hn]
  refine le_trans ?_ (add_le_add old a.issued)
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : a.p.walk.labels.birth i = 0 <;> simp [pool,P,h]

theorem in_pool (hη : η ≤ 1/4) (cut : a.x.Cut k)
    {e : Bool} {v} (hv : v ≤ a.x.n) (ht : a.x.t v ≤ 6)
    {j : Fin (a.x.b v).m} {i : a.Piece} (hi : i ∈ a.tagged k e v j) :
    a.pool i.1 := by
  by_cases hb : a.p.walk.labels.birth i.1 = 0
  · right
    have ht' : a.p.walk.labels.sign i.1 = some e := (mem_filter.mp (a.tagged_mem.mp hi).2).2
    refine ⟨by rw [ht']; simp,?_⟩
    induction v with
    | zero =>
      intro h
      obtain ⟨hn,hsel⟩ := a.tagged_mem.mp hi
      have hp : a.p.walk.labels.loc 0 i.1 = j.val :=
        (a.p.walk.labels.cohort.present (mem_filter.mp hsel).1).2.2
      apply hn
      unfold omitSlot
      rw [ite_eq_left (Nat.zero_le _),← hp,h]
    | succ v ih =>
      have hn : a.p.run.tr.birth i ≠ v+1 := by
        change a.p.walk.labels.birth i.1 ≠ v+1
        rw [hb]; omega
      obtain ⟨l,_,hl⟩ := a.previous hη cut hv ht hi hn
      exact ih (Nat.le_of_succ_le hv) ((a.p.walk.rows _ (Nat.le_of_succ_le hv)).time.trans ht) hl
  exact Or.inl hb

def stock (k z : ℕ) (e : Bool) (i : (a.others k z).Edge) :=
  a.tagged k e i.1.val i.2

theorem transit (hη : η ≤ 1/4) (cut : a.x.Cut k) (hz : a.EndSix z) :
    (a.others k z).Carries a.p.run.tr.order (a.stock k z) := by
  refine ⟨Nat.succ_le_succ hz.index,?_,?_⟩
  · intro e j i hi
    exact a.p.run.shock_labels.2.1 e _ ((Nat.le_of_lt_succ j.1.isLt).trans hz.index)
      j.2 i (a.tagged_mem.mp hi).2
  intro e j i hi hb
  rcases j with ⟨⟨v,hv⟩,j⟩
  change v < z+1 at hv
  change i ∈ a.tagged k e v j at hi
  change a.p.run.tr.birth i ≠ v at hb
  cases v with
  | zero =>
    exact (hb (Nat.eq_zero_of_le_zero
      (a.p.run.shock_labels.2.1 e 0 (Nat.zero_le _) j i (a.tagged_mem.mp hi).2).1)).elim
  | succ v =>
    have hle := Nat.le_of_lt_succ hv
    have h6 := (a.p.walk.time_mono hle (hz.index.trans (Nat.le_succ _))).trans hz.time.1
    obtain ⟨l,hl,hsel⟩ := a.previous hη cut (hle.trans hz.index) h6 hi hb
    refine ⟨⟨⟨v,show v < z+1 by omega⟩,l⟩,rfl,?_,hsel⟩
    change a.exitAt v l = a.entry (v+1) j
    unfold exitAt entry
    rw [a.stop_left hz hle,hl]

theorem stock_mass (hz : a.EndSix z) (e : Bool) (i : (a.others k z).Edge) :
    (a.others k z).linkMass e i = ∑ q ∈ a.stock k z e i, a.p.run.w q := by
  change FrontHistory.directedShock (if a.omitSlot k i.1.val i.2 then .auxiliary 0
    else (a.x.b i.1.val).f i.2) e = ∑ q ∈ a.tagged k e i.1.val i.2, a.p.run.w q
  unfold tagged
  split
  · simp [FrontHistory.directedShock,SliceFront.shockMass]
  exact a.p.run.shock_labels.1 e _ ((Nat.le_of_lt_succ i.1.isLt).trans hz.index) _

theorem others_direction (hg : 1 < γ) (hz : a.EndSix z)
    (e : Bool) (i : (a.others k z).Edge) (hp : 0 < (a.others k z).linkMass e i) :
    if e then (a.others k z).startX i ≤ (a.others k z).endX i
    else (a.others k z).endX i ≤ (a.others k z).startX i := by
  have hm := (a.ledger_valid hg hz).2.2.1 i.1.val i.1.isLt i.2
  change 0 < FrontHistory.directedShock (if a.omitSlot k i.1.val i.2 then .auxiliary 0
    else (a.x.b i.1.val).f i.2) e at hp
  split at hp
  · simp [FrontHistory.directedShock,SliceFront.shockMass] at hp
  change ((a.x.b i.1.val).f i.2).Moves (a.entry i.1.val i.2) (a.exitAt i.1.val i.2) at hm
  cases he : (a.x.b i.1.val).f i.2 with
  | auxiliary => simp [he,FrontHistory.directedShock,SliceFront.shockMass] at hp
  | wave u v σ =>
    fin_cases v <;> cases e <;>
      simp [he,FrontHistory.directedShock,SliceFront.shockMass,SliceFront.Moves] at hp hm ⊢ <;> exact hm


def otherBudget :=
  (4*L*b^2+V) + V + (L*b^2+2*∑ i,d.w i+V) + smallCost C (a.x.b 0)

theorem other_variation (hg : 1 < γ) (hη : η ≤ 1/4)
    (cut : a.x.Cut k) (hz : a.EndSix z) (hB : a.otherBudget ≤ 1/2) :
    eVariationOn ((a.others k z).deposited γ) (Set.Ioo 0 1) ≤
      ENNReal.ofReal (16*shockCoeff γ*a.otherBudget^3) := by
  let S := Finset.univ.filter (fun i : a.Piece => a.pool i.1)
  refine EntropyRows.carried_variation a.p.run.w a.p.run.nonneg hg hB (a.transit hη cut hz)
    (a.stock_mass hz) (a.others_direction hg hz) S ?_ ?_
  · intro e i w hw
    have hv : i.1.val ≤ z := Nat.le_of_lt_succ i.1.isLt
    have ht := (a.p.walk.time_mono hv (hz.index.trans (Nat.le_succ _))).trans hz.time.1
    exact mem_filter.mpr ⟨mem_univ _,a.in_pool hη cut (hv.trans hz.index) ht hw⟩
  exact (a.p.walk.labels.cohort.selected a.pool).trans_le (a.pool_bound a.q.early)

end Glass.TrainMesh12.Passage

