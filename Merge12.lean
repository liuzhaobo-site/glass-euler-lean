import Closing12
import Gain12

/-! §5. A contact between two surviving right shocks is a merger
of their slots. Among simultaneous interactions we select the actual
edge on which the slots first agree. -/

noncomputable section
open Finset
namespace Glass.Walk12.Chain
open New12 Initial12 Evolution12 Interaction12 StartRow12

variable {γ δ ε C X b r t : ℝ} {K : Set Point} {a : SlabData}
  {B m n : ℕ} {x : Chain} {M Z : ℝ → ℝ}

structure Cut (x : Chain) (n : ℕ) : Prop where
  index : n ≤ x.n
  time : x.t n ≤ 2
  stop : 2 < x.t (n+1)
  last : ∀ k ≤ x.n, x.t k ≤ 2 → k ≤ n

namespace Base
variable (h : x.Base γ δ ε C X K B)

include h in
theorem time_mono {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ x.n+1) : x.t k ≤ x.t l := by
  induction l,hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => exact (ih (by omega)).trans (h.rows l (by omega)).time

include h in
theorem time_nn {l : ℕ} (hl : l ≤ x.n+1) : 0 ≤ x.t l :=
  h.start.ge.trans (h.time_mono (Nat.zero_le _) hl)

def joins (j i : h.book.Key) (v : ℕ) : Prop :=
  h.labels.loc v i ≠ h.labels.loc v j ∧ h.labels.loc (v+1) i = h.labels.loc (v+1) j

theorem same_later {i j : h.book.Key} {u v : ℕ} (hu : u ≤ v)
    (hi : h.labels.birth i ≤ u) (hj : h.labels.birth j ≤ u)
    (he : h.labels.loc u i = h.labels.loc u j) :
    h.labels.loc v i = h.labels.loc v j := by
  induction v,hu using Nat.le_induction with
  | base => exact he
  | succ k hk ih =>
    have step (w : h.book.Key) (hw : h.labels.birth w ≤ u) :
        h.labels.loc (k+1) w = (x.s k).shift (h.labels.loc k w) := by
      simp only [Transfers.loc,site,ite_eq_left (hw.trans hk)]; rfl
    rw [step i hi,step j hj,ih]

theorem joins_unique {j i : h.book.Key} (hi : h.labels.birth i = 0) (hj : h.labels.birth j = 0)
    {u v : ℕ} (hu : h.joins j i u) (hv : h.joins j i v) : u = v := by
  rcases lt_trichotomy u v with hlt|he|hgt
  · exact (hv.1 (h.same_later hlt (hi.trans_le (Nat.zero_le _)) (hj.trans_le (Nat.zero_le _)) hu.2)).elim
  · exact he
  exact (hu.1 (h.same_later hgt (hi.trans_le (Nat.zero_le _)) (hj.trans_le (Nat.zero_le _)) hv.2)).elim

end Base

theorem Cut.before (h : x.Base γ δ ε C X K B) (cut : x.Cut n) {k : ℕ} (hk : k ≤ n) :
    x.t k ∈ Set.Icc (0:ℝ) 2 := by
  have hl := cut.index
  exact ⟨h.time_nn (by omega),(h.time_mono hk (by omega)).trans cut.time⟩

theorem Cut.right_row (h : x.Base γ δ ε C X K B) (cut : x.Cut n)
    (ht : t ∈ Set.Icc (0:ℝ) 2) :
    ∃ l ≤ n, t ∈ Set.Ico (x.t l) (x.t (l+1)) := by
  let S := (range (n+1)).filter fun k => x.t k ≤ t
  have hn : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),h.start.trans_le ht.1⟩⟩
  let l := S.max' hn
  obtain ⟨hl,hl'⟩ := mem_filter.mp (S.max'_mem hn)
  have hle : l ≤ n := Nat.le_of_lt_succ (mem_range.mp hl)
  refine ⟨l,hle,hl',?_⟩
  rcases hle.eq_or_lt with he|he
  · rw [he]; exact ht.2.trans_lt cut.stop
  exact lt_of_not_ge fun hh => (Nat.not_succ_le_self l)
    (S.le_max' (l+1) (mem_filter.mpr ⟨mem_range.mpr (Nat.succ_lt_succ he),hh⟩))

end Glass.Walk12.Chain

namespace Glass.TrainMesh12.Passage
open New12 Initial12 Evolution12 Interaction12 Walk12 Walk12.Chain
open scoped Classical

variable {γ δ ε D C L V η r c b t : ℝ} {K : Set Point} {n m k : ℕ}
  {d : TrainData n c b} {U : Path} {M Z : ℝ → ℝ}
  (a : Passage d K γ δ ε C L V η r m U M)

abbrev mainKey := a.p.walk.key a.q.main
abbrev tailKey (i : Fin n) := a.p.walk.key (a.q.index i)

/-- Equality at a time strictly before the end of a flight forces
the same slot. This includes its initial face and uses the speed
difference, without assuming genericity of the outgoing shock set. -/
theorem same_slot (H : Box γ D ε K)
    (hcost : rearCost C (a.x.b 0) a.q.main.val ≤ r) (hc : ClosingBand γ D b r)
    (hb : 0 < b) (cut : a.x.Cut k) (j : ↥(a.p.walk.survivors k))
    (hj : j.val ≤ a.q.main) (hZ : a.p.walk.OnRow (a.p.walk.key j.val) Z)
    (ht : t ∈ Set.Icc (0:ℝ) 2) (he : Z t = M t)
    {v : ℕ} (hv : v ≤ k) (h : t ∈ Set.Ico (a.x.t v) (a.x.t (v+1))) :
    a.p.walk.labels.loc v (a.p.walk.key j.val) = a.p.walk.labels.loc v a.mainKey := by
  have hk := hv.trans cut.index
  have hr := a.p.walk.rows v hk
  have ht' := Set.Ico_subset_Icc_self h
  let s : Obs a.x k := ⟨v,t,hv,ht',ht.2⟩
  obtain ⟨l,hl,ho,hw,ha,hv',hpos⟩ := a.motion.rows v hk (h.1.trans ht.2)
  have hp := a.p.walk.survivor_live k j s
  obtain ⟨u,hu,hd,_⟩ := a.p.walk.front _ v hk
    ((a.p.walk.key_data _).1.trans_le (Nat.zero_le _)) hp
  have hd' := hd.symm.trans ((a.p.walk.launch j.val).2.1.trans (a.p.walk.survivor_data k j).1.1)
  have h₁ : a.p.walk.shockAt k s j = slabPos (a.x.b v) t u := by
    simp [Base.shockAt,s,Base.path,hu,FrontHistory.position,Chain.G]
  have h₂ : Z t = slabPos (a.x.b v) t u := (hZ _ hk _ ht ht').trans h₁
  have h₃ := a.p.walk.shock_strip cut.index s j
  rw [h₁] at h₃
  change 1/2+5/4*t < _ at h₃
  have h₄ : 1/2+5/4*t < slabPos (a.x.b v) t u := by linarith only [h₃]
  rw [h₂,hpos _ ht ht'] at he
  have hkind : a.p.walk.labels.kind a.mainKey = 2 := by
    have hx := (a.p.walk.launch a.q.main).2.1.trans a.q.front_label
    by_contra hn
    unfold mainKey at hn
    norm_num [Transfers.dir,hn] at hx
  have hord := a.p.walk.labels.ordered hk (a.p.walk.key_data _).1 a.motion.alive.1
    hp (a.motion.alive.2 v hk (h.1.trans ht.2))
    ((a.p.walk.survivor_kind k j).trans hkind.symm)
    (by rw [(a.p.walk.key_data _).2,(a.p.walk.key_data _).2]; exact hj)
  change a.p.walk.labels.loc v (a.p.walk.key j.val) ≤ a.p.walk.labels.loc v
    (a.p.walk.key a.q.main) at hord
  unfold mainKey
  rw [hu,hl] at hord ⊢
  rcases hord.eq_or_lt with hh|hh
  · exact hh
  have hlt : u < l := hh
  have hm := (a.p.walk.between_mass a.p.selected a.p.coeff.le a.small _ v hk l hl ht' u h₄).trans hcost
  have hvel := rear_velocity H hr.legal ((a.p.guards v hk).2 (h.1.trans_lt h.2))
    u l hd' ho hlt hw ha hm hc.size hc.radius hc.cubic hc.small
  have hs : 0 < (a.x.b v).s u - (a.x.b v).s l := by
    linarith only [hb,hvel,(abs_le.mp hv').2,hc.gap]
  have hface := hr.faces.2 hlt.le
  unfold slabPos at he hface
  linarith only [he,hface,mul_pos hs (sub_pos.mpr h.2)]

/-- The same retained label first enters the main slot at a unique
edge. Several edges at the contact time are allowed. -/
theorem merged (H : Box γ D ε K)
    (hcost : rearCost C (a.x.b 0) a.q.main.val ≤ r) (hc : ClosingBand γ D b r)
    (hb : 0 < b) (cut : a.x.Cut k)
    {A : a.p.walk.Marks k} {i : Fin n} {y : ℝ}
    (hi : 0 < a.q.retained A i) (ha : a.Absorbed A i y) :
    ∃ v : Fin k, a.p.walk.joins a.mainKey (a.tailKey i) v.val ∧
      |M (a.x.t (v.val+1)) - 3 - y| < 1/(4*((n:ℝ)+1)) := by
  obtain ⟨j,Z,t,hj,_,_,hz,ht,he,hpre,hloc⟩ := ha
  have hw : 0 < d.w i := by
    by_contra hn
    simp [Layout.retained,hn] at hi
  have hord : j.val < a.q.main := by
    rw [hj,Layout.index,dite_eq_left hw]; exact (a.q.behind i hw).1
  have ht' := Set.Ico_subset_Icc_self ht
  obtain ⟨l,hl,hrow⟩ := Cut.right_row a.p.walk cut ht'
  have heq := a.same_slot H hcost hc hb cut j hord.le hz ht' he hl hrow
  let P (v : ℕ) := a.p.walk.labels.loc v (a.p.walk.key j.val) =
    a.p.walk.labels.loc v a.mainKey
  have hex : ∃ v, P v := ⟨l,heq⟩
  let q := Nat.find hex
  have hq : P q := Nat.find_spec hex
  have hle : q ≤ l := Nat.find_min' hex heq
  have hpos : 0 < q := by
    by_contra! hzero
    have h₀ : P 0 := (Nat.eq_zero_of_le_zero hzero) ▸ hq
    have h₁ : a.p.walk.labels.start (a.p.walk.key j.val) = a.p.walk.labels.start a.mainKey := h₀
    rw [(a.p.walk.key_data _).2,mainKey,(a.p.walk.key_data _).2] at h₁
    exact hord.ne (Fin.ext h₁)
  have htime : a.x.t q = t := by
    have hn := cut.index
    have hq' := hle.trans hl
    apply le_antisymm ((a.p.walk.time_mono hle (by omega)).trans hrow.1)
    by_contra! hw'
    have hqt := Cut.before a.p.walk cut hq'
    have hs : a.x.t q ∈ Set.Icc (a.x.t q) (a.x.t (q+1)) :=
      ⟨le_rfl,(a.p.walk.rows q (by omega)).time⟩
    have hlt := hpre _ ⟨hqt.1,hw'⟩
    rw [hz _ (by omega) _ hqt hs,a.motion.through _ (by omega) _ hqt hs] at hlt
    unfold P mainKey at hq
    simp only [Base.path,hq,lt_self_iff_false] at hlt
  let v : Fin k := ⟨q-1,by omega⟩
  have hsucc : v.val+1 = q := Nat.sub_add_cancel hpos
  have hne : ¬ P v.val := Nat.find_min hex (by change q-1 < q; omega)
  refine ⟨v,?_,?_⟩
  · unfold tailKey
    rw [← hj,Base.joins,hsucc]
    exact ⟨hne,hq⟩
  rwa [hsucc,htime]

/-- Trim solver overshoot to the prescribed weight. This ensures
the total retained weight never exceeds the input budget. -/
def share (A : a.p.walk.Marks k) (i : Fin n) := min (a.q.retained A i) (d.w i)
def gets (A : a.p.walk.Marks k) (v : ℕ) (i : Fin n) :=
  0 < a.q.retained A i ∧ a.p.walk.joins a.mainKey (a.tailKey i) v
def added (A : a.p.walk.Marks k) (v : ℕ) :=
  ∑ i with a.gets A v i, a.share A i

def center (i : Fin n) := (((i.val+1:ℕ):ℝ))/((n+1:ℕ):ℝ)
def atVertex (v : ℕ) := M (a.x.t (v+1))-3

variable (A : a.p.walk.Marks k)

theorem share_nn (i : Fin n) : 0 ≤ a.share A i :=
  le_min (a.q.retained_nn A i) (d.nonneg i)

theorem added_nn (v : ℕ) : 0 ≤ a.added A v :=
  sum_nonneg fun i _ => a.share_nn A i

theorem share_error : (∑ i, |a.share A i-d.w i|) ≤ ∑ i, |a.q.retained A i-d.w i| := by
  apply sum_le_sum
  intro i _
  unfold share
  rcases le_total (a.q.retained A i) (d.w i) with he|he
  · rw [min_eq_left he]
  rw [min_eq_right he,sub_self,abs_zero]
  exact abs_nonneg _

theorem gets_unique {u v : ℕ} {i : Fin n} (hu : a.gets A u i) (hv : a.gets A v i) : u = v :=
  a.p.walk.joins_unique (a.p.walk.key_data _).1 (a.p.walk.key_data _).1 hu.2 hv.2

/-- Each positive retained share has exactly one entry edge, lying
in the correct middle-cell margin. -/
def Local : Prop :=
  ∀ i, 0 < a.q.retained A i → ∃ v : Fin k, a.gets A v.val i ∧
    |a.atVertex v.val - center i| < 1/(4*((n:ℝ)+1))

theorem local_of_absorbed (H : Box γ D ε K)
    (hcost : rearCost C (a.x.b 0) a.q.main.val ≤ r) (hc : ClosingBand γ D b r)
    (hb : 0 < b) (cut : a.x.Cut k)
    (ha : ∀ i, 0 < a.q.retained A i → a.Absorbed A i (center i)) :
    a.Local A := by
  intro i hi
  obtain ⟨v,hv,hl⟩ := a.merged H hcost hc hb cut hi (ha i hi)
  exact ⟨v,⟨hi,hv⟩,hl⟩

private theorem center_unique {x : ℝ} {i j : Fin n}
    (hi : |x-center i| < 1/(4*((n:ℝ)+1))) (hj : |x-center j| < 1/(4*((n:ℝ)+1))) :
    i = j := by
  have step {u v : Fin n} (hu : |x-center u| < 1/(4*((n:ℝ)+1)))
      (hv : |x-center v| < 1/(4*((n:ℝ)+1))) (hlt : u < v) : False := by
    have hh : 1/((n:ℝ)+1) ≤ center v - center u := by
      unfold center
      rw [← sub_div]
      push_cast
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hl : (u.val:ℝ)+1 ≤ v.val := by exact_mod_cast (show u.val+1 ≤ v.val from hlt)
      linarith only [hl]
    have he : 1/((n:ℝ)+1) = 4*(1/(4*((n:ℝ)+1))) := by field_simp
    linarith only [(abs_lt.mp hu).2,(abs_lt.mp hv).1,hh,he,
      show 0 < 1/(4*((n:ℝ)+1)) by positivity]
  rcases lt_trichotomy i j with h|h|h
  · exact (step hi hj h).elim
  · exact h
  exact (step hj hi h).elim

def edgeCell (hn : 0 < n) (v : Fin k) : Fin n :=
  if h : ∃ i, a.gets A v.val i then Classical.choose h else ⟨0,hn⟩

theorem located (hl : a.Local A) {v : ℕ} {i : Fin n} (hv : a.gets A v i) :
    |a.atVertex v-center i| < 1/(4*((n:ℝ)+1)) := by
  obtain ⟨u,hu,he⟩ := hl i hv.1
  rwa [a.gets_unique A hv hu]

theorem cell_eq (hn : 0 < n) (hl : a.Local A) {v : Fin k} {i : Fin n}
    (hv : a.gets A v.val i) : a.edgeCell A hn v = i := by
  have hex : ∃ i, a.gets A v.val i := ⟨i,hv⟩
  rw [edgeCell,dite_eq_left hex]
  exact center_unique (a.located A hl (Classical.choose_spec hex)) (a.located A hl hv)

theorem localized (hn : 0 < n) (hl : a.Local A) :
    Gain12.Localized (a.edgeCell A hn) (fun v => a.added A v.val)
      (fun v => a.atVertex v.val) := by
  intro v hv
  have hex : ∃ i, a.gets A v.val i := by
    by_contra! hn
    simp [added,hn] at hv
  obtain ⟨i,hi⟩ := hex
  rw [a.cell_eq A hn hl hi]
  have hu := (a.located A hl hi).le
  simpa only [center,Nat.cast_add,Nat.cast_one] using hu

theorem added_by_cell (hn : 0 < n) (hl : a.Local A) (i : Fin n) :
    Gain12.mass (a.edgeCell A hn) (fun v => a.added A v.val) i = a.share A i := by
  have he (v : Fin k) :
      (if i = a.edgeCell A hn v then a.added A v.val else 0) =
      if a.gets A v.val i then a.share A i else 0 := by
    by_cases hv : a.gets A v.val i
    · rw [a.cell_eq A hn hl hv,ite_eq_left rfl,ite_eq_left hv]
      apply sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _,hv⟩)
      intro j hj hne
      exact (hne ((a.cell_eq A hn hl (mem_filter.mp hj).2).symm.trans (a.cell_eq A hn hl hv))).elim
    rw [ite_eq_right hv]
    split
    next h =>
      apply sum_eq_zero
      intro j hj
      exact (hv ((h.trans (a.cell_eq A hn hl (mem_filter.mp hj).2)).symm ▸ (mem_filter.mp hj).2)).elim
    rfl
  unfold Gain12.mass
  simp_rw [he]
  rcases (a.q.retained_nn A i).eq_or_lt with hz|hz
  · have hzero : a.share A i = 0 := by simp [share,← hz,min_eq_left (d.nonneg i)]
    simp [hzero]
  obtain ⟨v,hv,_⟩ := hl i hz
  rw [sum_eq_single_of_mem v (mem_univ _),ite_eq_left hv]
  intro u _ hne
  exact ite_eq_right (fun he' => hne (Fin.ext (a.gets_unique A he' hv)))

theorem added_total (hn : 0 < n) (hl : a.Local A) :
    (∑ v : Fin k, a.added A v.val) = ∑ i, a.share A i := by
  simp_rw [← a.added_by_cell A hn hl,Gain12.mass]
  rw [sum_comm]
  simp

end Glass.TrainMesh12.Passage

