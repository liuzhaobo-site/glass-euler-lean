import Crossing12

/-! Stop an entropy ledger at the slant graph. A frozen entropy step
is represented by a stationary contact in the scalar ledger only. The
front history and the solution on the spacetime strip are unchanged. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace Glass.Evolution12.Run.Slant
open New12
variable {G : FrontHistory} {ι : Type} [Fintype ι] [DecidableEq ι]
  {γ b δ C S D A V M B : ℝ} {K : Set (ℝ × ℝ × ℝ)} {m : ℕ}
  {r : Run G ι γ 1 δ C S K m} {u : Path} {p : State}

def alive (G : FrontHistory) (γ b : ℝ) (k : ℕ) (i : Fin (G.b k).m) : Prop :=
  G.t k ≤ wall γ b (slabPos (G.b k) (G.t k) i)
instance (G : FrontHistory) (γ b : ℝ) (k : ℕ) (i : Fin (G.b k).m) :
    Decidable (alive G γ b k i) := by unfold alive; infer_instance

structure Stops (G : FrontHistory) (γ b : ℝ) where
  t : ∀ k, Fin (G.b k).m → ℝ
  valid : ∀ k ≤ G.N, ∀ i, t k i ∈ Icc (G.t k) (G.t (k+1))
  early : ∀ k ≤ G.N, ∀ i, ¬ alive G γ b k i → t k i = G.t k
  late : ∀ k ≤ G.N, ∀ i, G.t (k+1) ≤ wall γ b (slabPos (G.b k) (G.t (k+1)) i) →
    alive G γ b k i ∧ t k i = G.t (k+1)
  lower : ∀ k ≤ G.N, ∀ i, t k i < G.t (k+1) → wall γ b (slabPos (G.b k) (t k i) i) ≤ t k i
  upper : ∀ k ≤ G.N, ∀ i, G.t k < t k i → t k i ≤ wall γ b (slabPos (G.b k) (t k i) i)

theorem stops (hg : 1 < γ) (hb : 0 < b) (h : r.Fast b) : Nonempty (Stops G γ b) := by
  have H (k : ℕ) (i : Fin (G.b k).m) : ∃ t : ℝ, k ≤ G.N →
      t ∈ Icc (G.t k) (G.t (k+1)) ∧
      (¬ alive G γ b k i → t = G.t k) ∧
      (G.t (k+1) ≤ wall γ b (slabPos (G.b k) (G.t (k+1)) i) →
        alive G γ b k i ∧ t = G.t (k+1)) ∧
      (t < G.t (k+1) → wall γ b (slabPos (G.b k) t i) ≤ t) ∧
      (G.t k < t → t ≤ wall γ b (slabPos (G.b k) t i)) := by
    by_cases hk : k ≤ G.N
    · have ht : G.t k ≤ G.t (k+1) :=
        r.time (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)
      by_cases he : G.t (k+1) ≤ wall γ b (slabPos (G.b k) (G.t (k+1)) i)
      · have ha : alive G γ b k i :=
          sub_nonpos.mp (((h.slab hg hb hk i).monotone ht).trans (sub_nonpos.mpr he))
        exact ⟨_,fun _ => ⟨⟨ht,le_rfl⟩,fun hx => (hx ha).elim,fun _ => ⟨ha,rfl⟩,
          fun hx => (lt_irrefl _ hx).elim,fun _ => he⟩⟩
      by_cases ha : alive G γ b k i
      · let f := fun t => t-wall γ b (slabPos (G.b k) t i)
        have hc : Continuous f := by unfold f wall clip slabPos; fun_prop
        obtain ⟨t,ht',he'⟩ := intermediate_value_Icc ht hc.continuousOn
          (show (0:ℝ) ∈ Icc (f (G.t k)) (f (G.t (k+1))) from
            ⟨sub_nonpos.mpr ha,(sub_pos.mpr (lt_of_not_ge he)).le⟩)
        have hh := sub_eq_zero.mp he'
        exact ⟨t,fun _ => ⟨ht',fun hx => (hx ha).elim,fun hx => (he hx).elim,
          fun _ => hh.ge,fun _ => hh.le⟩⟩
      exact ⟨_,fun _ => ⟨⟨le_rfl,ht⟩,fun _ => rfl,fun hx => (he hx).elim,
        fun _ => (lt_of_not_ge ha).le,fun hx => (lt_irrefl _ hx).elim⟩⟩
    exact ⟨0,fun hx => (hk hx).elim⟩
  choose t ht using H
  exact ⟨⟨t,fun k hk i => (ht k i hk).1,fun k hk i => (ht k i hk).2.1,
    fun k hk i => (ht k i hk).2.2.1,fun k hk i => (ht k i hk).2.2.2.1,
    fun k hk i => (ht k i hk).2.2.2.2⟩⟩

variable (Z : Stops G γ b)

def Stops.finish (k : ℕ) (i : Fin (G.b k).m) := slabPos (G.b k) (Z.t k i) i

private theorem wall_at (hg : 1 < γ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (y : ℝ) :
    y ≤ x ↔ wall γ b x ≤ wall γ b y := by
  unfold wall
  rw [add_le_add_iff_left,div_le_div_iff_of_pos_right (chi_pos hg b),sub_le_sub_iff_left,
    show clip x = x by simp [clip,min_eq_left hx.2.le,max_eq_right hx.1.le]]
  exact ⟨fun h => max_le hx.1.le ((min_le_left _ _).trans h),
    fun h => (min_le_iff.mp ((le_max_right _ _).trans h)).resolve_right hx.2.not_ge⟩

/-- At a vertical probe x, stopping each segment at its own graph
intersection has exactly the effect of stopping the whole slab at Γ(x). -/
theorem Stops.test (hg : 1 < γ) (hb : 0 < b) (h : r.Fast b)
    {k : ℕ} (hk : k ≤ G.N) (i : Fin (G.b k).m) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    Z.finish k i ≤ x ↔
      slabPos (G.b k) (max (G.t k) (min (G.t (k+1)) (wall γ b x))) i ≤ x := by
  let t := max (G.t k) (min (G.t (k+1)) (wall γ b x))
  have hh := Z.valid k hk i
  unfold Stops.finish
  rw [wall_at hg hx,wall_at hg hx]
  rcases lt_trichotomy (Z.t k i) t with he|he|he
  · have ht : Z.t k i < min (G.t (k+1)) (wall γ b x) :=
      (lt_max_iff.mp he).resolve_left hh.1.not_gt
    have ht' : t ≤ wall γ b x :=
      (max_le (hh.1.trans (lt_min_iff.mp ht).2.le) (min_le_right _ _))
    have ha := Z.lower k hk i (lt_min_iff.mp ht).1
    have hz : wall γ b (slabPos (G.b k) t i) < t :=
      sub_pos.mp ((sub_nonneg.mpr ha).trans_lt (h.slab hg hb hk i he))
    exact iff_of_false ((ha.trans_lt (lt_min_iff.mp ht).2).not_ge) ((hz.trans_le ht').not_ge)
  · rw [he]
  · have ht : wall γ b x < Z.t k i :=
      (min_lt_iff.mp ((max_lt_iff.mp he).2)).resolve_left hh.2.not_gt
    have ht' : wall γ b x ≤ t := le_max_of_le_right (le_min (ht.le.trans hh.2) le_rfl)
    have ha := Z.upper k hk i (max_lt_iff.mp he).1
    have hz : t < wall γ b (slabPos (G.b k) t i) :=
      sub_neg.mp ((h.slab hg hb hk i he).trans_le (sub_nonpos.mpr ha))
    exact iff_of_true (ht.le.trans ha) (ht'.trans hz.le)


/-- A signed finite step function, stored as a list of stationary
entropy jumps in the projected ledger. -/
structure Steps where
  n : ℕ
  x : Fin n → ℝ
  w : Fin n → ℝ

namespace Steps
def value (p : Steps) := leftTailSum p.x p.w
def add (p q : Steps) : Steps :=
  ⟨p.n+q.n,Fin.append p.x q.x,Fin.append p.w q.w⟩
abbrev neg (p : Steps) : Steps := ⟨p.n,p.x,fun i => -p.w i⟩

theorem value_add (p q : Steps) (x : ℝ) : (p.add q).value x = p.value x + q.value x := by
  change (∑ i : Fin (p.n+q.n), if Fin.append p.x q.x i ≤ x then Fin.append p.w q.w i else 0) = _
  rw [Fin.sum_univ_add]
  simp [value,leftTailSum]

theorem value_neg (p : Steps) (x : ℝ) : p.neg.value x = -p.value x := by
  simp [neg,value,leftTailSum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p.x i ≤ x <;> simp [h]

def row (γ : ℝ) {n : ℕ} (x : Fin n → ℝ) (f : Fin n → SliceFront) : Steps :=
  ⟨n,x,fun i => ((f i).deltaState γ).2.2⟩
end Steps

def contact (w : ℝ) := SliceFront.wave 0 1 w

@[simp] theorem contact_value (γ w : ℝ) : ((contact w).deltaState γ).2.2 = w := by
  simp [contact,SliceFront.deltaState,spaceWave]

@[simp] theorem contact_empty (w : ℝ) (d : Bool) :
    FrontHistory.directedShock (contact w) d = 0 := by
  simp [contact,FrontHistory.directedShock,SliceFront.shockMass]

namespace Stops

def frozen : ℕ → Steps
  | 0 => ⟨0,Fin.elim0,Fin.elim0⟩
  | k+1 => ((frozen k).add (Steps.row γ (Z.finish k) (G.b k).f)).add
      (Steps.row γ (slabPos (G.b k) (G.t (k+1))) (G.b k).f).neg

theorem frozen_succ (k : ℕ) (x : ℝ) :
    (Z.frozen (k+1)).value x = (Z.frozen k).value x +
      entropyTail γ (Z.finish k) (G.b k).f x -
      entropyTail γ (slabPos (G.b k) (G.t (k+1))) (G.b k).f x := by
  rw [frozen,Steps.value_add,Steps.value_add,Steps.value_neg,sub_eq_add_neg]
  rfl

def update (G : FrontHistory) (γ b : ℝ) (k : ℕ) (i : Fin (G.b k).m) : SliceFront :=
  if alive G γ b k i then (G.b k).f i else contact (((G.b k).f i).deltaState γ).2.2

def join (k : ℕ) (x : Fin (G.b k).m → ℝ) := Fin.append x (Z.frozen k).x
def entry (k : ℕ) :=
  Fin.append (update G γ b k) (fun i => contact ((Z.frozen k).w i))

theorem join_tail (k : ℕ) (x : Fin (G.b k).m → ℝ) (y : ℝ) :
    entropyTail γ (Z.join k x) (Z.entry k) y =
      entropyTail γ x (G.b k).f y + (Z.frozen k).value y := by
  have he (i) : ((update G γ b k i).deltaState γ).2.2 = (((G.b k).f i).deltaState γ).2.2 := by
    unfold update
    split <;> simp
  simp [entropyTail,Steps.value,leftTailSum,join,entry,Fin.sum_univ_add,he]

theorem extra (k : ℕ) : (∑ i, (Z.entry k i).extra) ≤ ∑ i, ((G.b k).f i).extra := by
  have hn (w : ℝ) : (contact w).extra = 0 := rfl
  simp only [entry,Fin.sum_univ_add,Fin.append_left,Fin.append_right,hn,
    Finset.sum_const_zero,add_zero]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold update
  split
  · exact le_rfl
  · rw [hn]
    cases (G.b k).f i <;> simp [SliceFront.extra]

abbrev rows (p : State) (u : Path) : EntropyRows where
  N := G.N+1
  t := G.t
  m := fun k => (G.b k).m+(Z.frozen k).n
  x := fun k => Z.join k (slabPos (G.b k) (G.t k))
  y := fun k => Z.join k (Z.finish k)
  f := Z.entry
  S := fun k x => entropy γ (u (G.t k) x) - entropy γ p + (Z.frozen k).value x

theorem travel (hS : 0 ≤ S) (he : G.Evolves γ δ M B S K p u) (k : ℕ) (hk : k ≤ G.N) :
    ∀ j : Fin ((G.b k).m+(Z.frozen k).n),
      let x := Z.join k (slabPos (G.b k) (G.t k)) j
      let y := Z.join k (Z.finish k) j
      (Z.entry k j).Moves x y ∧ |x-y| ≤ S*(G.t (k+1)-G.t k) := by
  have ht : G.t k ≤ G.t (k+1) := he.2.1 (mem_Iic.mpr (by omega))
    (mem_Iic.mpr (by omega)) (by omega)
  have hs := mul_nonneg hS (sub_nonneg.mpr ht)
  intro j
  cases j using Fin.addCases with
  | left i =>
    simp only [join,entry,Fin.append_left]
    have h₀ := Z.valid k hk i
    obtain ⟨hv,hm⟩ := (he.2.2.2.2 k hk).2.2.2.2.2.2
    have h := scaled_flight (G.b k) i zero_lt_one h₀.1 (hv i) (hm i)
    simp only [div_one] at h
    refine ⟨?_,h.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub h₀.2 le_rfl) hS)⟩
    unfold update
    split
    · exact h.1
    · rename_i hi
      simp [contact,SliceFront.Moves,finish,Z.early k hk i hi]
  | right i =>
    simp [join,entry,contact,SliceFront.Moves,hs]


private theorem tail (hg : 1 < γ) (he : G.Evolves γ δ M B S K p u)
    {k : ℕ} (hk : k ≤ G.N) {s : ℝ} (hs : s ∈ Icc (G.t k) (G.t (k+1))) (x : ℝ) :
    entropyTail γ (slabPos (G.b k) s) (G.b k).f x = entropy γ (u s x)-entropy γ p := by
  obtain ⟨hm,hf,_,_,hp,ht,_⟩ := he.2.2.2.2 k hk
  rw [(hm _ hs).2,← hp]
  exact ((slab_sound hg (hm _ hs).1 hf ht).2 x).2

theorem valid_rows (hg : 1 < γ) (hS : 0 ≤ S) (he : G.Evolves γ δ M B S K p u) :
    (Z.rows p u).Valid γ 8 S B := by
  unfold EntropyRows.Valid
  simp only [rows]
  refine ⟨he.2.1,by rw [he.2.2.1,he.2.2.2.1,sub_zero],fun k hk i =>
    (Z.travel hS he k (Nat.le_of_lt_succ hk) i).1,?_,?_,fun k hk =>
      (Z.extra k).trans (he.2.2.2.2 k (Nat.le_of_lt_succ hk)).2.2.2.1,fun k hk i =>
        (Z.travel hS he k (Nat.le_of_lt_succ hk) i).2⟩
  · intro k hk
    have ht : G.t k ≤ G.t (k+1) := he.2.1 (mem_Iic.mpr (by omega))
      (mem_Iic.mpr (by omega)) (by omega)
    filter_upwards with x
    rw [Z.join_tail,tail hg he (Nat.le_of_lt_succ hk) ⟨le_rfl,ht⟩]
  · intro k hk
    have ht : G.t k ≤ G.t (k+1) := he.2.1 (mem_Iic.mpr (by omega))
      (mem_Iic.mpr (by omega)) (by omega)
    filter_upwards with x
    rw [Z.join_tail,Z.frozen_succ,tail hg he (Nat.le_of_lt_succ hk) ⟨ht,le_rfl⟩]
    ring

theorem gain_step (hg : 1 < γ) (hb : 0 < b) (h : r.Fast b)
    (he : G.Evolves γ δ M B S K p u) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    {k : ℕ} (hk : k ≤ G.N) :
    entropyTail γ (Z.finish k) (G.b k).f x - (entropy γ (u (G.t k) x)-entropy γ p) =
    entropy γ (u (min (G.t (k+1)) (wall γ b x)) x) -
      entropy γ (u (min (G.t k) (wall γ b x)) x) := by
  let t := max (G.t k) (min (G.t (k+1)) (wall γ b x))
  have ht : G.t k ≤ G.t (k+1) := he.2.1 (mem_Iic.mpr (by omega))
    (mem_Iic.mpr (by omega)) (by omega)
  have hm : t ∈ Icc (G.t k) (G.t (k+1)) :=
    ⟨le_max_left _ _,max_le ht (min_le_left _ _)⟩
  have hz : entropyTail γ (Z.finish k) (G.b k).f x =
      entropyTail γ (slabPos (G.b k) t) (G.b k).f x := by
    unfold entropyTail leftTailSum
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Z.test hg hb h hk i hx,t]
  rw [hz,tail hg he hk hm]
  rcases le_total (G.t k) (wall γ b x) with h'|h'
  · rw [show t = min (G.t (k+1)) (wall γ b x) from max_eq_right (le_min ht h'),
      min_eq_left h']
    ring
  rw [min_eq_right h',min_eq_right (h'.trans ht),
    show t = G.t k from max_eq_left ((min_le_right _ _).trans h'),sub_self,sub_self]

theorem gain (hg : 1 < γ) (hb : 0 < b) (h : r.Fast b)
    (he : G.Evolves γ δ M B S K p u) :
    ∀ᵐ x ∂dx 1, (Z.rows p u).changeS x =
      entropy γ (Trains.slopeTrace γ b u (1*x)) - entropy γ (u 0 (1*x)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hz (k : ℕ) (hk : k ≤ G.N+1) :
      (Z.rows p u).S k x = entropy γ (u (min (G.t k) (wall γ b x)) x)-entropy γ p := by
    induction k with
    | zero =>
      have h₀ : G.t 0 ≤ wall γ b x := by linarith [r.start,(wall_bounds hg hb x).1]
      have hz₀ : (Z.frozen 0).value x = 0 := by
        change (∑ i : Fin 0, if (Fin.elim0 i : ℝ) ≤ x then (Fin.elim0 i : ℝ) else 0) = 0
        simp
      simp only [hz₀,add_zero,min_eq_left h₀]
    | succ k ih =>
      have h₁ := ih (by omega)
      have ht : G.t k ≤ G.t (k+1) := he.2.1 (mem_Iic.mpr (by omega))
        (mem_Iic.mpr (by omega)) (by omega)
      simp only at h₁ ⊢
      rw [Z.frozen_succ,tail hg he (Nat.le_of_succ_le_succ hk) ⟨ht,le_rfl⟩]
      linarith only [h₁,Z.gain_step hg hb h he hx (Nat.le_of_succ_le_succ hk)]
  have h₁ : wall γ b x ≤ G.t (G.N+1) := by linarith [he.2.2.2.1,(wall_bounds hg hb x).2]
  have h₀ : G.t 0 ≤ wall γ b x := by linarith [r.start,(wall_bounds hg hb x).1]
  change (Z.rows p u).S (G.N+1) x - (Z.rows p u).S 0 x = _
  rw [hz _ le_rfl,hz 0 (Nat.zero_le _),min_eq_left h₀,min_eq_right h₁,
    r.start,one_mul,Trains.slopeTrace,wall,show clip x = x by
      simp [clip,min_eq_left hx.2.le,max_eq_right hx.1.le]]
  ring


def group (r : Run G ι γ 1 δ C S K m) (d : Bool) (k : ℕ) :
    Fin ((G.b k).m+(Z.frozen k).n) → Finset ι :=
  Fin.append (fun i => if alive G γ b k i then r.selected d k i else ∅) (fun _ => ∅)

def labels (r : Run G ι γ 1 δ C S K m) (p : State) (u : Path)
    (d : Bool) (e : (Z.rows p u).Edge) : Finset ι := Z.group r d e.1.val e.2

theorem masses (r : Run G ι γ 1 δ C S K m) (p : State) (u : Path)
    (d : Bool) (e : (Z.rows p u).Edge) :
    (Z.rows p u).linkMass d e = ∑ l ∈ Z.labels r p u d e, r.w l := by
  rcases e with ⟨⟨k,hk⟩,i⟩
  change k < G.N+1 at hk
  change Fin ((G.b k).m+(Z.frozen k).n) at i
  change FrontHistory.directedShock (Z.entry k i) d = ∑ l ∈ Z.group r d k i, r.w l
  cases i using Fin.addCases with
  | left j =>
    simp only [entry,group,Fin.append_left,update]
    split
    · exact r.shock_labels.1 d k (Nat.le_of_lt_succ hk) j
    · simp
  | right j => simp [entry,group]

theorem carries (r : Run G ι γ 1 δ C S K m) (p : State) (u : Path) :
    (Z.rows p u).Carries r.tr.order (Z.labels r p u) := by
  refine ⟨le_rfl,?_,?_⟩
  · rintro d ⟨⟨k,hk⟩,i⟩ l hl
    change k < G.N+1 at hk
    change Fin ((G.b k).m+(Z.frozen k).n) at i
    change l ∈ Z.group r d k i at hl
    cases i using Fin.addCases with
    | left j =>
      simp only [group,Fin.append_left] at hl
      split at hl
      · exact r.shock_labels.2.1 d k (Nat.le_of_lt_succ hk) j l hl
      · simp at hl
    | right j => simp [group] at hl
  · rintro d ⟨⟨k,hk⟩,i⟩ l hl hb
    change k < G.N+1 at hk
    change Fin ((G.b k).m+(Z.frozen k).n) at i
    change l ∈ Z.group r d k i at hl
    change r.tr.order.born l ≠ k at hb
    cases i using Fin.addCases with
    | right j => simp [group] at hl
    | left j =>
      simp only [group,Fin.append_left] at hl
      by_cases ha : alive G γ b k j
      · rw [ite_eq_left ha] at hl
        cases k with
        | zero =>
          exact (hb (Nat.eq_zero_of_le_zero (r.shock_labels.2.1 d 0 (Nat.zero_le _) j l hl).1)).elim
        | succ k =>
          obtain ⟨q,hq,hl'⟩ := r.shock_labels.2.2 d k (by omega) j l hl hb
          have hq' : G.t (k+1) ≤ wall γ b (slabPos (G.b k) (G.t (k+1)) q) := by
            rw [hq]
            exact ha
          obtain ⟨h₀,h₁⟩ := Z.late k (by omega) q hq'
          refine ⟨⟨⟨k,show k < G.N+1 by omega⟩,q.castAdd (Z.frozen k).n⟩,rfl,?_,?_⟩
          · change Z.join k (Z.finish k) (q.castAdd _) =
              Z.join (k+1) (slabPos (G.b (k+1)) (G.t (k+1))) (j.castAdd _)
            simp only [join,Fin.append_left,finish,h₁,hq]
          · change l ∈ Z.group r d k (q.castAdd _)
            simpa only [group,Fin.append_left,ite_eq_left h₀] using hl'
      · simp [ha] at hl
end Stops

theorem recorded (hg : 1 < γ) (hb : 0 < b) (hS : 0 ≤ S) (h : r.Fast b)
    (he : G.Evolves γ δ M B S K p u) (hm : r.tr.order.moving r.w G.N ≤ A) :
    RecordedGain γ 1 A 8 S B (u 0) (Trains.slopeTrace γ b u) := by
  obtain ⟨Z⟩ := stops hg hb h
  exact carrier_gain r.w r.nonneg (Z.carries r p u) (Z.masses r p u)
    hm (Z.valid_rows hg hS he) (Z.gain hg hb h he)


theorem history (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1) (hS : 0 ≤ S)
    (hδ : δ ≤ b/64) (hv : V ≤ b/64) (hD : WaveConstant γ D K) (h : r.Initial D A V M)
    (he : G.Evolves γ δ M r.aux S K (reference γ) u) :
    Trains.History γ b A V S M δ r.aux K (reference γ) 4 u := by
  have hm : r.tr.order.moving r.w G.N ≤ A := by
    have hp := (r.tr.order.prefix_mass r.w r.nonneg r.coeff r.small r.cost G.N le_rfl).2.1
    have hn : 0 ≤ r.tr.order.moving r.w 0 := Finset.sum_nonneg fun i _ => r.nonneg i
    linarith only [hp,hn,(r.tr.order.moving_le r.w r.nonneg G.N).2,h.2.1]
  exact section_history hg hb hb' hδ hv hD h he
    (recorded hg hb hS (fast hg hb hb' hδ hv hD h) he hm)

private theorem widen_gain {f g : Profile} {W : ℝ}
    (h : RecordedGain γ 1 A 8 S B f g) (hl : B ≤ W) :
    RecordedGain γ 1 A 8 S W f g := by
  obtain ⟨ι,κ,h₁,h₂,h₃,h₄,E,F,P,h₅,h₆,h₇,⟨ht,hd,hm,hx,hy,hb,hs⟩,he,hg⟩ := h
  exact ⟨ι,κ,h₁,h₂,h₃,h₄,E,F,P,h₅,h₆,h₇,⟨ht,hd,hm,hx,hy,
    fun k hk => (hb k hk).trans hl,hs⟩,he,hg⟩

theorem resolve {f : Profile} {e : ℝ} (k : ℕ)
    (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1) (hS : 0 ≤ S)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ b/64) (hv : V ≤ b/64) (hD : WaveConstant γ D K)
    (h : Resolved γ 1 δ M S A V D K m f e) :
    ∃ u : Path, Trains.History γ b A V S M δ ((1/2:ℝ)^(m+1)*M) K (reference γ) k u ∧
      l1 1 (u 0) f ≤ e := by
  obtain ⟨G,α,fi,de,C,r,hend,hr,he⟩ := h
  have haux : r.aux ≤ (1/2:ℝ)^(m+1)*M := mul_le_mul_of_nonneg_left hr.1 (by positivity)
  obtain ⟨U,h₀,hu⟩ := r.evolves hend hg hδ₀ hr.1 le_rfl
  have he' : G.Evolves γ δ M ((1/2:ℝ)^(m+1)*M) S K (reference γ) U := by
    refine ⟨hu.1,hu.2.1,hu.2.2.1,hu.2.2.2.1,?_⟩
    intro n hn
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hu.2.2.2.2 n hn
    exact ⟨h₁,h₂,h₃,h₄.trans haux,h₅⟩
  refine ⟨U,⟨⟨G,α,fi,de,r.tr.L,r.tr.R,r.tr.order,r.w,C,he',r.labels hD hr⟩,?_⟩,
    by rw [h₀]; exact he⟩
  intro _
  obtain ⟨a,ha⟩ := (history hg hb hb' hS hδ hv hD hr hu).2 rfl
  exact ⟨a,ha.ordered,ha.crossing,ha.base,ha.tail,ha.wave,ha.mass,ha.small,ha.sound,
    ha.error.trans haux,ha.residual,ha.fresh,widen_gain ha.gain haux⟩


open scoped Topology

/-- Finite runs with a common initial mass bound. No graph data are
required, including on the last passage. -/
def Approx (γ S J R D ρ : ℝ) (K : Set (ℝ × ℝ × ℝ)) (f : Profile) : Prop :=
  ∃ (M : ℝ) (δ e : ℕ → ℝ), 0 ≤ M ∧ 2*M ≤ R*ρ ∧ (∀ i, 0 ≤ δ i) ∧
    Tendsto δ atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ i, Resolved γ 1 (δ i) M S (J*Trains.amp γ f) (J*Trains.size γ f) D K i f (e i)

theorem ready {J R ρ : ℝ} {f : Profile} (k : ℕ)
    (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1) (hS : 0 ≤ S)
    (hv : J*Trains.size γ f ≤ b/64) (hD : WaveConstant γ D K)
    (h : Approx γ S J R D ρ K f) : Trains.Ready γ b J (R*ρ) K k f := by
  obtain ⟨M,δ,e,hM,hm,hδ,ht,he,hh⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds
    (show 0 < b/64 by positivity)))
  let n : ℕ → ℕ := fun i => i+N
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i N) tendsto_id
  choose F hF hinit using fun i => resolve k hg hb hb' hS (hδ (n i))
    (hN _ (Nat.le_add_left N i)).le hv hD (hh (n i))
  let B := fun i : ℕ => (1/2:ℝ)^(i+1)*M
  have hB : Tendsto B atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
    simpa only [B,pow_succ,zero_mul] using (hp.mul_const (1/2:ℝ)).mul_const M
  refine ⟨S,M,δ ∘ n,B ∘ n,F,hS,ht.comp hn,hB.comp hn,
    fun i => by simp only [Function.comp_apply,B]; positivity,?_,hF,
    squeeze_zero (fun i => l1_nonneg _ _ _) hinit (he.comp hn)⟩
  intro i
  have h₁ : B (n i) ≤ M := mul_le_of_le_one_left hM (pow_le_one₀ (by norm_num) (by norm_num))
  exact (add_le_add (le_refl M) h₁).trans (by linarith only [hm])

theorem five {J R : ℝ} (hg : 1 < γ) (hk : IsCompact K) (hS : 0 ≤ S)
    (hJ : 0 ≤ J) (hR : 0 < R) (hD : WaveConstant γ D K) :
    ∃ G ε : ℝ, 1 ≤ G ∧ 0 < ε ∧ ∀ {b c r : ℝ} {f : Profile},
    0 < b → b ≤ 1 → 0 < r → G^5*r ≤ c*b → c*b ≤ ε → J*c ≤ 1/64 →
    Near 1 (reference γ) r f →
    (∀ k < 5, ∀ g : Profile, Near 1 (reference γ) (G^k*r) g →
      Approx γ S J R D (G^k*r) K g) →
    ∃ (F : ℕ → Profile) (U : ℕ → Path), F 0 = f ∧
      Trains.Restarted γ J c b F U ∧ (∀ k ≤ 5, Near 1 (reference γ) (G^k*r) (F k)) := by
  obtain ⟨G,ε,hG,hε,H⟩ := Trains.restart_five hg hk hR
  refine ⟨G,ε,hG,hε,?_⟩
  intro b c r f hb hb' hr h₁ h₂ h₃ hf h
  apply H hr h₁ h₂ hf
  intro k hk' g h₀
  have hG' := zero_lt_one.trans_le hG
  have hs : Trains.size γ g ≤ G^k*r := (exact_initial_size (by positivity) h₀).2.1
  have ht : G^k*r ≤ c*b :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG hk'.le) hr.le).trans h₁
  refine ready k hg hb hb' hS ?_ hD (h k hk' g h₀)
  exact (mul_le_mul_of_nonneg_left (hs.trans ht) hJ).trans
    (by linarith only [mul_le_mul_of_nonneg_right h₃ hb.le])

end Glass.Evolution12.Run.Slant

#print axioms Glass.Evolution12.Run.Slant.Stops.carries
#print axioms Glass.Evolution12.Run.Slant.recorded
#print axioms Glass.Evolution12.Run.Slant.history
#print axioms Glass.Evolution12.Run.Slant.ready
#print axioms Glass.Evolution12.Run.Slant.five

