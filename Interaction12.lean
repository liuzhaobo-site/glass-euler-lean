import Batch12
import Initial12
import Next.EventSolver

/-! Binary Riemann interactions on a physical row. We retain a single
step for any continuing wave and allow a new rarefaction to occupy
arbitrarily many outgoing sites. The exact, simplified and auxiliary
crossing solvers all carry their actual endpoint and charge. -/
noncomputable section
open Set Real Metric
namespace Glass.Interaction12
open Initial12 New12 Evolution12

variable {γ δ D ε w d C t : ℝ} {K : Set Point} {p q z : Point} {i : Fin 3}

def Range (a : Fin 4) (s : ℝ) : Prop :=
  (a = 0 → s ∈ Icc (-(5/4):ℝ) (-(3/4))) ∧ (a = 1 → s = 0) ∧
  (a = 2 → s ∈ Icc (3/4:ℝ) (5/4)) ∧ (a = 3 → s = 2)

theorem Range.lt {a b : Fin 4} {s v : ℝ} (hs : Range a s) (hv : Range b v)
    (h : a < b) : s < v := by
  fin_cases a <;> fin_cases b <;> norm_num [Range] at hs hv h <;> linarith

def Legal (γ δ : ℝ) (K : Set Point) (f : SliceFront) (p q : Point) (s : ℝ) : Prop :=
  f.OnRow γ δ 2 K p q s ∧ Motion f s ∧ Range (family f) s ∧ 0 < size f

structure Piece where
  n : ℕ
  p : ℕ → Point
  f : ℕ → SliceFront
  s : ℕ → ℝ

namespace Piece
variable {b c : Piece}

def mass (b : Piece) := ∑ j ∈ Finset.range b.n, size (b.f j)

def Valid (γ δ : ℝ) (K : Set Point) (b : Piece) (p q : Point) : Prop :=
  b.p 0 = p ∧ b.p b.n = q ∧
    (∀ j < b.n, Legal γ δ K (b.f j) (b.p j) (b.p (j+1)) (b.s j)) ∧
    StrictMonoOn b.s (Iio b.n)

def join (b c : Piece) : Piece :=
  ⟨b.n+c.n,fun j => if j < b.n then b.p j else c.p (j-b.n),
    fun j => if j < b.n then b.f j else c.f (j-b.n),
    fun j => if j < b.n then b.s j else c.s (j-b.n)⟩

theorem mass_join (b c : Piece) : (b.join c).mass = b.mass+c.mass := by
  unfold mass
  change ∑ j ∈ Finset.range (b.n+c.n), size ((b.join c).f j) = _
  rw [Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun j hj => by simp [join,Finset.mem_range.mp hj]
  exact Finset.sum_congr rfl fun j _ => by simp [join]

theorem Valid.join (h : Valid γ δ K b p q) (g : Valid γ δ K c q z)
    (hs : ∀ j < b.n, ∀ k < c.n, family (b.f j) < family (c.f k)) :
    Valid γ δ K (b.join c) p z := by
  have hp (j : ℕ) (hj : j ≤ b.n) : (b.join c).p j = b.p j := by
    rcases hj.eq_or_lt with rfl|hh
    · simp [Piece.join,g.1,h.2.1]
    simp [Piece.join,hh]
  refine ⟨(hp _ (Nat.zero_le _)).trans h.1,by simp [Piece.join,g.2.1],?_,?_⟩
  · intro j hj
    change j < b.n+c.n at hj
    by_cases hl : j < b.n
    · rw [hp j hl.le,hp _ hl]
      simpa only [Piece.join,ite_eq_left hl] using h.2.2.1 j hl
    have he : j+1-b.n = j-b.n+1 := by omega
    simpa only [Piece.join,ite_eq_right hl,ite_eq_right (by omega : ¬j+1 < b.n),he] using
      g.2.2.1 (j-b.n) (by omega)
  intro j hj k hk hjk
  change j < b.n+c.n at hj
  change k < b.n+c.n at hk
  change (if j < b.n then b.s j else c.s (j-b.n)) <
    (if k < b.n then b.s k else c.s (k-b.n))
  split_ifs with hl hr hr
  · exact h.2.2.2 hl hr hjk
  · have hv := g.2.2.1 (k-b.n) (by omega)
    exact (h.2.2.1 j hl).2.2.1.lt hv.2.2.1 (hs _ hl _ (by omega))
  · omega
  exact g.2.2.2 (show j-b.n < c.n by omega) (show k-b.n < c.n by omega) (by omega)

theorem families {a : Fin 4} (h : ∀ j < b.n, family (b.f j) < a)
    (g : ∀ k < c.n, family (c.f k) < a) :
    ∀ j < (b.join c).n, family ((b.join c).f j) < a := by
  intro j hj
  simp only [join] at hj ⊢
  split
  · exact h _ ‹_›
  exact g _ (by omega)

def empty (p : Point) : Piece := ⟨0,fun _ => p,fun _ => .auxiliary 0,fun _ => 0⟩

theorem empty_valid (p : Point) : Valid γ δ K (empty p) p p := by
  simp [Valid,empty,StrictMonoOn]

def single (p q : Point) (f : SliceFront) (s : ℝ) : Piece :=
  ⟨1,fun j => if j = 0 then p else q,fun _ => f,fun _ => s⟩

theorem single_valid {f : SliceFront} {s : ℝ} (h : Legal γ δ K f p q s) :
    Valid γ δ K (single p q f s) p q := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j
    exact h
  intro j hj k hk hjk
  change k < 1 at hk
  omega

end Piece

/-- A positive acoustic front is assigned an interior speed. This leaves
room to adjust it before the next maximal flight. -/
def OpenStep (γ : ℝ) (i : Fin 3) (d : ℝ) (p : Point) (s : ℝ) : Prop :=
  0 < d → i ≠ 1 → s ∈ Ioo (fanSpeed γ i p) (fanSpeed γ i (spaceWave γ i d p))

theorem step_bound (H : Box γ D ε K) (hw : 0 ≤ w) (hp : ‖p-base γ‖ ≤ D*w)
    (hb : w+|d| ≤ ε) (i : Fin 3) :
    ‖spaceWave γ i d p - base γ‖ ≤ D*(w+|d|) := by
  have hD := H.lip.1
  have hk : p ∈ K := H.inside (mem_closedBall.mpr (by
    rw [dist_eq_norm]
    exact hp.trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (abs_nonneg _)).trans hb) hD.le)))
  rw [← dist_eq_norm]
  refine (dist_triangle _ p _).trans ?_
  rw [dist_eq_norm,dist_eq_norm,mul_add,add_comm (D*w)]
  exact add_le_add (H.lip.2 i _ hk d
    (((le_add_of_nonneg_left hw).trans hb).trans H.one)) hp

theorem make_step (H : Box γ D ε K) (hδ : 0 < δ) (hw : 0 ≤ w)
    (hp : ‖p-base γ‖ ≤ D*w) (hb : w+|d| ≤ ε) (hd : d ≠ 0)
    (hi : 0 < d → i ≠ 1 → d ≤ δ) :
    ∃ s, Legal γ δ K (.wave p i d) p (spaceWave γ i d p) s ∧ OpenStep γ i d p s := by
  have hD := H.lip.1
  have hle := (le_add_of_nonneg_left hw).trans hb
  have hk : p ∈ closedBall (base γ) (D*ε) := by
    rw [mem_closedBall,dist_eq_norm]
    exact hp.trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (abs_nonneg _)).trans hb) hD.le)
  let P := spaceWave γ i d p
  have hP : P ∈ closedBall (base γ) (D*ε) := by
    rw [mem_closedBall,dist_eq_norm]
    exact (step_bound H hw hp hb i).trans (mul_le_mul_of_nonneg_left hb hD.le)
  obtain ⟨v,hv,_⟩ := H.single (i := i) hδ hw hp hb hi
  let s := if d ≤ 0 ∨ i = 1 then rowShockSpeed γ i d p else
    (fanSpeed γ i p + fanSpeed γ i P)/2
  have hs : OpenStep γ i d p s := by
    intro hh hn
    have hlt : fanSpeed γ i p < fanSpeed γ i P := positive_speed_lt H.gas (by omega) hh p
    unfold s
    rw [ite_eq_right (not_or.mpr ⟨hh.not_ge,hn⟩)]
    exact ⟨by linarith only [hlt],by linarith only [hlt]⟩
  have ha : FrontAccuracy γ δ K p i d s := by
    refine ⟨hv.1,hv.2.1,hv.2.2.1,?_⟩
    split
    · rename_i h
      simpa only [s,ite_eq_left h,sub_self,abs_zero] using hδ.le
    rename_i h
    push Not at h
    have hh := hv.2.2.2
    rw [ite_eq_right (not_or.mpr ⟨h.1.not_ge,h.2⟩)] at hh
    exact ⟨hh.1,fun h' => Ioo_subset_Icc_self (hs h' h.2),hh.2.2⟩
  have hl := abs_le.mp (H.band p hk (-d) (by rwa [abs_neg]))
  have hr := abs_le.mp (H.band P hP (-d) (by rwa [abs_neg]))
  have hx := abs_le.mp (H.band p hk 0 (by rw [abs_zero]; exact H.small.le))
  have hy := abs_le.mp (H.band P hP 0 (by rw [abs_zero]; exact H.small.le))
  rw [chi_zero,mul_one] at hx hy
  have hpos : 0 < size (.wave p i d) := by
    simpa [size,SliceFront.physicalMass,SliceFront.extra] using abs_pos.mpr hd
  refine ⟨s,⟨⟨rfl,rfl,ha⟩,?_,?_,hpos⟩,hs⟩
  all_goals
    fin_cases i
    · simp [Motion,s,SignedMotion,SliceFront.Moves,family,rowShockSpeed,fanSpeed,abs_le,Range]
      split_ifs <;> repeat' first | constructor | linarith only [hl,hx,hy]
    · simp [Motion,s,SignedMotion,SliceFront.Moves,family,rowShockSpeed,Range]
    · have bounds : 3/4 ≤ s ∧ s ≤ 5/4 := by
        unfold s
        split
        · change 3/4 ≤ acousticC γ P.1 P.2.2 * chi γ (-d) ∧
            acousticC γ P.1 P.2.2 * chi γ (-d) ≤ 5/4
          constructor <;> linarith only [hr]
        simp [fanSpeed]
        constructor <;> linarith only [hx,hy]
      simp [Motion,SignedMotion,SliceFront.Moves,family,abs_le,Range]
      repeat' first | constructor | linarith only [bounds]


structure Group (γ δ : ℝ) (K : Set Point) (p : Point) (i : Fin 3) (d : ℝ)
    (b : Piece) : Prop where
  valid : b.Valid γ δ K p (spaceWave γ i d p)
  mass : b.mass = |d|
  members : ∀ j < b.n, ∃ u, b.f j = .wave (b.p j) i u ∧
    (0 < u ↔ 0 < d) ∧ (u < 0 ↔ d < 0) ∧ OpenStep γ i u (b.p j) (b.s j)
  unsplit : d ≤ δ ∨ i = 1 → b.n ≤ 1

theorem Group.fam {b : Piece} (h : Group γ δ K p i d b) (j : ℕ) (hj : j < b.n) :
    family (b.f j) = i.castSucc := by
  obtain ⟨u,he,_⟩ := h.members j hj
  rw [he]
  rfl

def cap (ε δ : ℝ) : ℕ := ⌈ε/δ⌉₊+1

theorem group_exists (H : Box γ D ε K) (hδ : 0 < δ) (hw : 0 ≤ w)
    (hp : ‖p-base γ‖ ≤ D*w) (hb : w+|d| ≤ ε) (i : Fin 3) :
    ∃ b, Group γ δ K p i d b ∧ b.n ≤ cap ε δ := by
  by_cases hd : d = 0
  · subst d
    exact ⟨Piece.empty p,⟨by rw [spaceWave_zero H.gas]; exact Piece.empty_valid p,
      by simp [Piece.empty,Piece.mass],by simp [Piece.empty],by simp [Piece.empty]⟩,
      Nat.zero_le _⟩
  by_cases hi : d ≤ δ ∨ i = 1
  · obtain ⟨s,hs,ho⟩ := make_step (i := i) H hδ hw hp hb hd
      (fun _ hij => hi.resolve_right hij)
    refine ⟨Piece.single p (spaceWave γ i d p) (.wave p i d) s,⟨Piece.single_valid hs,
      by simp [Piece.mass,Piece.single,size,SliceFront.physicalMass,SliceFront.extra],
      ?_,fun _ => le_rfl⟩,Nat.succ_le_succ (Nat.zero_le _)⟩
    intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j
    exact ⟨d,rfl,Iff.rfl,Iff.rfl,ho⟩
  push Not at hi
  have hd' := hδ.trans hi.1
  let n := cap ε δ
  let a := d/(n:ℝ)
  let P (j : ℕ) := spaceWave γ i (j*a) p
  have hn' : 0 < (n:ℝ) := by unfold n cap; positivity
  have ha : 0 < a := div_pos hd' hn'
  have hna : n*a = d := mul_div_cancel₀ d hn'.ne'
  rw [abs_of_pos hd'] at hb
  have hz : a ≤ δ := by
    have hu : ε/δ ≤ n := by
      unfold n cap
      rw [Nat.cast_succ]
      exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
    exact (div_le_iff₀ hn').mpr (by linarith only [(div_le_iff₀ hδ).mp hu,hb,hw])
  have h₀ : P 0 = p := by simp [P,spaceWave_zero H.gas]
  have h₁ : P n = spaceWave γ i d p := by rw [show P n = spaceWave γ i (n*a) p from rfl,hna]
  have hstep (j : ℕ) (_ : j < n) : P (j+1) = spaceWave γ i a (P j) := by
    unfold P
    rw [spaceWave_add H.gas i (mul_nonneg (Nat.cast_nonneg j) ha.le) ha.le,
      Nat.cast_succ,add_mul,one_mul]
  have hmono : StrictMono (fun j => fanSpeed γ i (P j)) := by
    intro j k hjk
    exact fanSpeed_strictMono H.gas (by omega) p (mul_nonneg (Nat.cast_nonneg j) ha.le)
      (mul_nonneg (Nat.cast_nonneg k) ha.le)
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hjk) ha)
  have hsteps (j : ℕ) (hj : j < n) :
      ∃ s, Legal γ δ K (.wave (P j) i a) (P j) (P (j+1)) s ∧ OpenStep γ i a (P j) s := by
    have hh : (↑(j+1:ℕ):ℝ)*a ≤ d :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) ha.le).trans_eq hna
    rw [Nat.cast_succ,add_mul,one_mul] at hh
    have hj' : 0 ≤ (j:ℝ)*a := by positivity
    have hr : ‖P j-base γ‖ ≤ D*(w+j*a) := by
      have h := step_bound (d := j*a) H hw hp (by rw [abs_of_nonneg hj']; linarith) i
      rwa [abs_of_nonneg hj'] at h
    have hf : w+j*a+|a| ≤ ε := by rw [abs_of_pos ha]; linarith
    have he : P (j+1) = spaceWave γ i a (P j) := hstep j hj
    rw [he]
    exact make_step H hδ (add_nonneg hw hj') hr hf ha.ne' (fun _ _ => hz)
  choose! v hv using hsteps
  let b : Piece := ⟨n,P,fun j => .wave (P j) i a,v⟩
  refine ⟨b,⟨⟨h₀,h₁,fun j hj => (hv j hj).1,?_⟩,?_,?_,fun hh =>
    False.elim ((not_or.mpr ⟨hi.1.not_ge,hi.2⟩) hh)⟩,le_rfl⟩
  · intro j hj k hk hjk
    have he : P (j+1) = spaceWave γ i a (P j) := hstep j hj
    have hl := ((hv j hj).2 ha hi.2).2
    rw [← he] at hl
    exact hl.trans_le ((hmono.monotone
      (show j+1 ≤ k from hjk)).trans ((hv k hk).2 ha hi.2).1.le)
  · simp [Piece.mass,b,size,SliceFront.physicalMass,SliceFront.extra,abs_of_pos ha,
      abs_of_pos hd',hna]
  intro j hj
  refine ⟨a,rfl,iff_of_true ha hd',iff_of_false ha.not_gt hd'.not_gt,(hv j hj).2⟩

theorem group_aux (p z : Point) (hp : p ∈ K) (hz : p+z ∈ K) :
    ∃ b : Piece, b.Valid γ δ K p (p+z) ∧ b.mass = ‖z‖ ∧ b.n ≤ 1 ∧
      ∀ j < b.n, b.f j = .auxiliary z := by
  by_cases h : z = 0
  · subst z
    exact ⟨Piece.empty p,by rw [add_zero]; exact Piece.empty_valid p,
      by simp [Piece.mass,Piece.empty],by simp [Piece.empty],by simp [Piece.empty]⟩
  have hl : Legal γ δ K (.auxiliary z) p (p+z) 2 := by
    refine ⟨⟨hp,hz,by abel,by norm_num⟩,?_,?_,?_⟩
    · norm_num [Motion,SignedMotion,SliceFront.Moves,family]
    · norm_num [Range,family]
    simp [size,SliceFront.physicalMass,SliceFront.extra,h]
  exact ⟨Piece.single p (p+z) (.auxiliary z) 2,Piece.single_valid hl,
    by simp [Piece.mass,Piece.single,size,SliceFront.physicalMass,SliceFront.extra],
    le_rfl,fun _ _ => rfl⟩


structure Fan where
  l : Piece
  c : Piece
  r : Piece
  a : Piece

namespace Fan
variable {F : Fan} {A : WaveEvent.Result}

def row (F : Fan) := ((F.l.join F.c).join F.r).join F.a

def block (F : Fan) (a : Fin 4) :=
  if a = 0 then F.l else if a = 1 then F.c else if a = 2 then F.r else F.a

def slot (F : Fan) (a : Fin 4) : ℕ :=
  if a = 0 then 0 else if a = 1 then F.l.n else if a = 2 then F.l.n+F.c.n
  else F.l.n+F.c.n+F.r.n

theorem slot_mono (F : Fan) : Monotone F.slot := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [slot] at hab ⊢
  all_goals omega

theorem block_at (F : Fan) (a : Fin 4) {j : ℕ} (hj : j < (F.block a).n) :
    F.slot a+j < F.row.n ∧ F.row.f (F.slot a+j) = (F.block a).f j := by
  fin_cases a <;> simp [slot,row,block,Piece.join] at hj ⊢
  all_goals first | exact hj | constructor
  all_goals first | omega | split_ifs <;> first | rfl | omega

structure Realizes (γ δ : ℝ) (K : Set Point) (p : Point) (A : WaveEvent.Result)
    (F : Fan) : Prop where
  left : Group γ δ K p 0 A.1.1 F.l
  center : Group γ δ K (spaceWave γ 0 A.1.1 p) 1 A.1.2.1 F.c
  right : Group γ δ K (spaceWave γ 1 A.1.2.1 (spaceWave γ 0 A.1.1 p)) 2 A.1.2.2 F.r
  aux : F.a.Valid γ δ K (fanEnd γ p A.1) (fanEnd γ p A.1+A.2)
  cost : F.a.mass = ‖A.2‖
  count : F.a.n ≤ 1
  tail : ∀ j < F.a.n, F.a.f j = .auxiliary A.2

theorem Realizes.mass (h : Realizes γ δ K p A F) :
    F.row.mass = |A.1.1| + |A.1.2.1| + |A.1.2.2| + ‖A.2‖ := by
  rw [row,Piece.mass_join,Piece.mass_join,Piece.mass_join,h.cost,h.left.mass,
    h.center.mass,h.right.mass]

theorem Realizes.valid (h : Realizes γ δ K p A F) :
    F.row.Valid γ δ K p (fanEnd γ p A.1+A.2) := by
  have h₀ (j : ℕ) (hj : j < F.l.n) : family (F.l.f j) = 0 := h.left.fam j hj
  have h₁ (j : ℕ) (hj : j < F.c.n) : family (F.c.f j) = 1 := h.center.fam j hj
  have h₂ (j : ℕ) (hj : j < F.r.n) : family (F.r.f j) = 2 := h.right.fam j hj
  have h₃ (j : ℕ) (hj : j < F.a.n) : family (F.a.f j) = 3 := by rw [h.tail j hj]; rfl
  have hl := h.left.valid.join h.center.valid (by
    intro j hj k hk
    rw [h₀ j hj,h₁ k hk]
    decide)
  have hr := hl.join h.right.valid (by
    intro j hj k hk
    rw [h₂ k hk]
    exact Piece.families (fun n hn => by rw [h₀ n hn]; decide)
      (fun n hn => by rw [h₁ n hn]; decide) j hj)
  refine hr.join h.aux ?_
  intro j hj k hk
  rw [h₃ k hk]
  exact Piece.families (Piece.families (fun n hn => by rw [h₀ n hn]; decide)
    (fun n hn => by rw [h₁ n hn]; decide)) (fun n hn => by rw [h₂ n hn]; decide) j hj

theorem Realizes.unsplit (h : Realizes γ δ K p A F) (i : Fin 3)
    (hi : waveComponent i A.1 ≤ δ ∨ i = 1) :
    (F.block i.castSucc).n ≤ 1 := by
  fin_cases i
  · exact h.left.unsplit hi
  · exact h.center.unsplit hi
  exact h.right.unsplit hi

/-- A nonempty singleton family is exactly its signed strength, at the
slot used for the spliced trajectory. -/
theorem Group_singleton {b : Piece} (h : Group γ δ K p i d b) (hd : d ≠ 0)
    (hs : b.n ≤ 1) : b.n = 1 ∧ b.f 0 = .wave p i d := by
  have hn : b.n = 1 := by
    by_contra h₁
    have hz : b.n = 0 := by omega
    have hm := h.mass
    rw [Piece.mass,hz,Finset.range_zero,Finset.sum_empty] at hm
    exact hd (abs_eq_zero.mp hm.symm)
  obtain ⟨u,hu,hu₁,hu₂,_⟩ := h.members 0 (by omega)
  have hm := h.mass
  simp [Piece.mass,hn,hu,size,SliceFront.physicalMass,SliceFront.extra] at hm
  have he : u = d := by
    rcases lt_or_gt_of_ne hd with hd|hd
    · rwa [abs_of_neg (hu₂.mpr hd),abs_of_neg hd,neg_inj] at hm
    rwa [abs_of_pos (hu₁.mpr hd),abs_of_pos hd] at hm
  exact ⟨hn,by rw [hu,h.valid.1,he]⟩

theorem Realizes.single_at (h : Realizes γ δ K p A F) (i : Fin 3)
    (hd : waveComponent i A.1 ≠ 0) (hi : waveComponent i A.1 ≤ δ ∨ i = 1) :
    F.slot i.castSucc < F.row.n ∧
      ∃ q, F.row.f (F.slot i.castSucc) = .wave q i (waveComponent i A.1) := by
  have hs := h.unsplit i hi
  have hm : (F.block i.castSucc).n = 1 ∧
      ∃ q, (F.block i.castSucc).f 0 = .wave q i (waveComponent i A.1) := by
    fin_cases i
    · obtain ⟨h₁,h₂⟩ := Group_singleton h.left hd hs
      exact ⟨h₁,_,h₂⟩
    · obtain ⟨h₁,h₂⟩ := Group_singleton h.center hd hs
      exact ⟨h₁,_,h₂⟩
    obtain ⟨h₁,h₂⟩ := Group_singleton h.right hd hs
    exact ⟨h₁,_,h₂⟩
  obtain ⟨h₁,h₂⟩ := F.block_at i.castSucc (j := 0) (by rw [hm.1]; decide)
  exact ⟨h₁,h₂.symm ▸ hm.2⟩

theorem exists_fan (H : Box γ D ε K) (hδ : 0 < δ) (hw : 0 ≤ w)
    (hp : ‖p-base γ‖ ≤ D*w)
    (hb : w+(|A.1.1|+|A.1.2.1|+|A.1.2.2|) ≤ ε)
    (hq : fanEnd γ p A.1+A.2 ∈ K) :
    ∃ F, Realizes γ δ K p A F ∧ F.row.n ≤ 2*cap ε δ+2 := by
  have h₀ := abs_nonneg A.1.1
  have h₁ := abs_nonneg A.1.2.1
  have h₂ := abs_nonneg A.1.2.2
  have ha : w+|A.1.1| ≤ ε := by linarith
  have hb' : w+|A.1.1|+|A.1.2.1| ≤ ε := by linarith
  have hc : w+|A.1.1|+|A.1.2.1|+|A.1.2.2| ≤ ε := by linarith
  obtain ⟨l,hl,hln⟩ := group_exists H hδ hw hp ha 0
  have hp₁ := step_bound H hw hp ha 0
  obtain ⟨c,hm,_⟩ := group_exists H hδ (add_nonneg hw h₀) hp₁ hb' 1
  have hp₂ := step_bound H (add_nonneg hw h₀) hp₁ hb' 1
  obtain ⟨r,hr,hrn⟩ := group_exists H hδ (add_nonneg (add_nonneg hw h₀) h₁) hp₂ hc 2
  have hp₃ := step_bound H (add_nonneg (add_nonneg hw h₀) h₁) hp₂ hc 2
  have hp' : fanEnd γ p A.1 ∈ K := by
    apply H.inside
    rw [mem_closedBall,dist_eq_norm]
    exact hp₃.trans (mul_le_mul_of_nonneg_left hc H.lip.1.le)
  obtain ⟨a,hv,hcost,hcount,hend⟩ := group_aux (γ := γ) (δ := δ) _ _ hp' hq
  refine ⟨⟨l,c,r,a⟩,⟨hl,hm,hr,hv,hcost,hcount,hend⟩,?_⟩
  change l.n+c.n+r.n+a.n ≤ 2*cap ε δ+2
  have hcn := hm.unsplit (Or.inr rfl)
  omega

end Fan


/-- Identify the actual pair, with the choice of solver made only for
a physical/physical meeting. -/
def Input (simple : Bool) (l r : SliceFront) : WaveEvent → Prop
  | .ordinary i j x y m => m = simple ∧ ∃ p q, l = .wave p i x ∧ r = .wave q j y
  | .crossing e i x => l = .auxiliary e ∧ ∃ q, r = .wave q i x

theorem input_exists {l r : SliceFront} {s v : ℝ} (hl : Motion l s)
    (hr : Range (family r) v) (hh : v < s) (simple : Bool) : ∃ E, Input simple l r E := by
  cases r with
  | auxiliary e =>
    have he := hr.2.2.2 rfl
    exact False.elim ((abs_le.mp hl.1).2.not_gt (he ▸ hh))
  | wave q j y =>
    cases l with
    | wave p i x => exact ⟨.ordinary i j x y simple,rfl,p,q,rfl,rfl⟩
    | auxiliary e => exact ⟨.crossing e j y,rfl,q,rfl⟩

variable {A : WaveEvent.Result} {E : WaveEvent} {F : Fan}
  {l r : SliceFront} {s v : ℝ} {simple : Bool}

theorem Input.data (h : Input simple l r E)
    (hl : Legal γ δ K l p q s) (hr : Legal γ δ K r q z v) :
    p ∈ K ∧ z ∈ K ∧ E.leftSize = size l ∧ E.rightSize = size r ∧
      E.endPoint γ p = z := by
  cases E with
  | ordinary i j x y m =>
    obtain ⟨_,a,b,rfl,rfl⟩ := h
    obtain ⟨_,hq,hx⟩ := hl.1
    obtain ⟨_,hz,hy⟩ := hr.1
    exact ⟨hx.1,hz.symm ▸ hy.2.1,(add_zero _).symm,(add_zero _).symm,
      by rw [WaveEvent.endPoint,← hq,← hz]⟩
  | crossing e i x =>
    obtain ⟨rfl,a,rfl⟩ := h
    obtain ⟨hp,_,he,_⟩ := hl.1
    obtain ⟨_,hz,hy⟩ := hr.1
    exact ⟨hp,hz.symm ▸ hy.2.1,(zero_add _).symm,(add_zero _).symm,
      by rw [WaveEvent.endPoint,← he,add_sub_cancel,← hz]⟩

theorem output_mass (h : WaveEvent.Solves γ C p E A) :
    |A.1.1| + |A.1.2.1| + |A.1.2.2| + ‖A.2‖ ≤
      E.leftSize+E.rightSize+E.charge A := by
  cases E with
  | ordinary i j x y m =>
    simp only [WaveEvent.leftSize,WaveEvent.rightSize,WaveEvent.charge]
    linarith only [strengthMass_growth i j x y A.1]
  | crossing e i x =>
    have he : A.1 = waveSlot i x := h.2.1
    have hu : |A.1.1|+|A.1.2.1|+|A.1.2.2| = |x| := by
      rw [he]
      fin_cases i <;> simp [waveSlot]
    rw [hu,WaveEvent.leftSize,WaveEvent.rightSize,WaveEvent.charge]
    linarith only [norm_le_norm_sub_add A.2 e]

/-- A continuing positive acoustic step fits whenever its standard
multiplicative growth allowance fits. Newly generated steps do not
need this hypothesis and may occupy a full block. -/
theorem retained_slots {i j : Fin 3} {x y : ℝ} {m : Bool}
    (h : WaveEvent.Solves γ C p (.ordinary i j x y m) A)
    (hf : F.Realizes γ δ K p A) (hδ : 0 < δ) (hc : 0 ≤ C)
    (hij : i = j → 0 < x → y ≤ 0)
    (hx : 0 < x → i ≠ 1 → x*(1+C*|y|) ≤ δ)
    (hy : 0 < y → j ≠ 1 → y*(1+C*|x|) ≤ δ) :
    (0 < x ∨ waveComponent i A.1 < 0 → (F.block i.castSucc).n ≤ 1) ∧
    (0 < y ∨ waveComponent j A.1 < 0 → (F.block j.castSucc).n ≤ 1) := by
  have ha : ‖A.1 - (waveSlot i x + waveSlot j y)‖ ≤ C*|x| * |y| := h.2.2.1
  constructor
  · intro h'
    apply hf.unsplit
    by_cases hi : i = 1
    · exact Or.inr hi
    rcases h' with h'|h'
    · exact Or.inl ((le_max_left _ _).trans ((continuing_step i j h'
        (fun he => hij he h') hc ha).trans (hx h' hi)))
    exact Or.inl (h'.trans hδ).le
  intro h'
  apply hf.unsplit
  by_cases hj : j = 1
  · exact Or.inr hj
  rcases h' with h'|h'
  · exact Or.inl ((le_max_left _ _).trans ((continuing_step_right i j h'
      (fun he => le_of_not_gt fun hp => h'.not_ge (hij he hp)) hc ha).trans (hy h' hj)))
  exact Or.inl (h'.trans hδ).le

variable {b : SlabData} {u v' : Fin b.m}

def RowOK (γ δ : ℝ) (K : Set Point) (b : SlabData) : Prop :=
  ∀ j, Legal γ δ K (b.f j) (b.p j.val) (b.p (j.val+1)) (b.s j)

theorem RowOK.sort (h : RowOK γ δ K b) (hi : Incident b t u v') :
    family (b.f v') ≤ family (b.f u) ∧ (family (b.f u) ≠ 1 ∨ family (b.f v') ≠ 1) := by
  apply incident_families hi
  intro j
  obtain ⟨hl,hm,hr,ha⟩ := (h j).2.2.1
  exact ⟨fun e => by linarith only [(hl e).2],hm,
    fun e => ⟨by linarith only [(hr e).1],by linarith only [(hr e).2]⟩,ha⟩

def splice (hi : Incident b t u v') (h : RowOK γ δ K b) (F : Fan) : Splice where
  k := u.val
  w := F.row.n
  left := F.slot (family (b.f u))
  right := F.slot (family (b.f v'))
  a := family (b.f u)
  b := family (b.f v')
  approach := (h.sort hi).1
  moving := (h.sort hi).2
  sorted := F.slot_mono (h.sort hi).1
  merge := fun e => congrArg F.slot e

def speeds (b : SlabData) (k : ℕ) (F : Fan) (j : ℕ) :=
  let old (n : ℕ) := if h : n < b.m then b.s ⟨n,h⟩ else 0
  if j < k then old j else if j < k+F.row.n then F.row.s (j-k)
    else old (j-F.row.n+2)

theorem speeds_left (F : Fan) {j : Fin b.m} (h : j.val < u.val) :
    speeds b u.val F j.val = b.s j := by simp [speeds,h]

theorem speeds_right (F : Fan) {j : Fin b.m} (h : u.val+2 ≤ j.val) :
    speeds b u.val F (j.val-2+F.row.n) = b.s j := by
  have hn : ¬ j.val-2+F.row.n < u.val := by omega
  have hn' : ¬ j.val-2+F.row.n < u.val+F.row.n := by omega
  simp [speeds,hn,hn',Nat.sub_add_cancel (show 2 ≤ j.val by omega)]

theorem speeds_mid {j : ℕ} (h : j < F.row.n) :
    speeds b u.val F (u.val+j) = F.row.s j := by simp [speeds,h]

/-- A certified Riemann output is turned into the concrete spatial row.
Only the incoming pair is dropped, and all other speeds are unchanged. -/
theorem splice_fan (hi : Incident b t u v') (hm : Monotone (slabPos b t))
    (h : RowOK γ δ K b) (hf : F.row.Valid γ δ K (b.p u.val) (b.p (v'.val+1))) :
    ∃ d : Replace b t (splice hi h F), d.LocalSpeeds ∧ RowOK γ δ K d.row ∧
      (∀ j, d.localFront j = F.row.f j.val) ∧ d.localState = F.row.p ∧
      d.velocity = speeds b u.val F := by
  let d := replaceAt hm hi (splice hi h F) rfl F.row.p hf.1 hf.2.1
    (fun j => F.row.f j.val) (speeds b u.val F)
  refine ⟨d,⟨fun j hj => speeds_left F (u := u) hj,fun j hj => speeds_right F (u := u) hj,
    ?_⟩,?_,fun _ => rfl,rfl,rfl⟩
  · intro j k hj hjk hk
    change u.val ≤ j at hj
    change k < u.val+F.row.n at hk
    have hv (a : ℕ) (ha : u.val ≤ a) (hb : a < u.val+F.row.n) :
        d.velocity a = F.row.s (a-u.val) := by
      have he := speeds_mid (b := b) (u := u) (F := F) (j := a-u.val) (by omega)
      rwa [Nat.add_sub_of_le ha] at he
    rw [hv j hj (by omega),hv k (by omega) hk]
    exact hf.2.2.2 (show j-u.val < F.row.n by omega)
      (show k-u.val < F.row.n by omega) (by omega)
  apply d.lift_row (Legal γ δ K)
  · intro j hj
    change Legal _ _ _ _ _ _ (speeds b u.val F j.val)
    rw [speeds_left F (u := u) hj]
    exact h j
  · intro j hj
    change Legal _ _ _ _ _ _ (speeds b u.val F (j.val-2+F.row.n))
    rw [speeds_right F (u := u) hj]
    exact h j
  intro j
  change Legal _ _ _ _ _ _ (speeds b u.val F (u.val+j.val))
  rw [speeds_mid (show j.val < F.row.n from j.isLt)]
  exact hf.2.2.1 _ j.isLt


def mass (b : SlabData) := ∑ j, size (b.f j)
def atSite (b : SlabData) (j : ℕ) := if h : j < b.m then size (b.f ⟨j,h⟩) else 0

theorem mass_range (b : SlabData) : mass b = ∑ j ∈ Finset.range b.m, atSite b j := by
  rw [← Fin.sum_univ_eq_sum_range (atSite b)]
  simp [mass,atSite]

theorem mass_splice (hi : Incident b t u v') (h : RowOK γ δ K b)
    (d : Replace b t (splice hi h F)) (hd : ∀ j, d.localFront j = F.row.f j.val) :
    mass d.row + (size (b.f u)+size (b.f v')) = mass b + F.row.mass := by
  let a := b.m-(u.val+2)
  have hj := hi.1
  have hm : b.m = u.val+2+a := by unfold a; omega
  have hn : d.row.m = u.val+F.row.n+a := by
    change b.m-2+F.row.n = _
    omega
  have hmid (j : ℕ) (hj : j < F.row.n) :
      atSite d.row (u.val+j) = size (F.row.f j) := by
    have hk : u.val+j < d.row.m := by omega
    rw [atSite,dite_eq_left hk]
    change size (d.front' ⟨u.val+j,hk⟩) = _
    unfold Replace.front'
    split
    · rename_i hlt
      change u.val+j < u.val at hlt
      omega
    split
    · rw [hd]
      simp [splice]
    rename_i hlt
    change ¬ u.val+j < u.val+F.row.n at hlt
    omega
  have hbefore (j : ℕ) (hj : j < u.val) : atSite d.row j = atSite b j := by
    have hk : j < d.row.m := by omega
    rw [atSite,dite_eq_left hk,atSite,dite_eq_left (by omega : j < b.m)]
    change size (d.front' ⟨j,hk⟩) = _
    simp [Replace.front',splice,hj]
  have hafter (j : ℕ) (hj : j < a) :
      atSite d.row (u.val+F.row.n+j) = atSite b (u.val+2+j) := by
    have hk : u.val+F.row.n+j < d.row.m := by omega
    rw [atSite,dite_eq_left hk,atSite,dite_eq_left (by omega : u.val+2+j < b.m)]
    change size (d.front' ⟨u.val+F.row.n+j,hk⟩) = _
    unfold Replace.front'
    split
    · rename_i hlt
      change u.val+F.row.n+j < u.val at hlt
      omega
    split
    · rename_i hlt
      change u.val+F.row.n+j < u.val+F.row.n at hlt
      omega
    congr 2
    exact Fin.ext (by simp only [splice]; omega)
  have hw : (∑ j ∈ Finset.range F.row.n, atSite d.row (u.val+j)) = F.row.mass :=
    Finset.sum_congr rfl fun j hj => hmid j (Finset.mem_range.mp hj)
  have hl : (∑ j ∈ Finset.range u.val, atSite d.row j) =
      ∑ j ∈ Finset.range u.val, atSite b j :=
    Finset.sum_congr rfl fun j hj => hbefore j (Finset.mem_range.mp hj)
  have hr : (∑ j ∈ Finset.range a, atSite d.row (u.val+F.row.n+j)) =
      ∑ j ∈ Finset.range a, atSite b (u.val+2+j) :=
    Finset.sum_congr rfl fun j hj => hafter j (Finset.mem_range.mp hj)
  have hx : (∑ j ∈ Finset.range 2, atSite b (u.val+j)) =
      size (b.f u)+size (b.f v') := by
    rw [Finset.sum_range_succ,Finset.sum_range_one,← hj]
    simp [atSite]
  rw [mass_range,mass_range,hn]
  have hsplit : (∑ j ∈ Finset.range b.m, atSite b j) =
      ∑ j ∈ Finset.range (u.val+2+a), atSite b j := congrArg (fun n =>
        ∑ j ∈ Finset.range n, atSite b j) hm
  rw [hsplit,Finset.sum_range_add,Finset.sum_range_add,Finset.sum_range_add (f := atSite b),
    Finset.sum_range_add (f := atSite b),hl,hr,hw,hx]
  ring

theorem row_bound (H : Box γ D ε K) (h : RowOK γ δ K b) (h₀ : b.p 0 = base γ)
    (j : Fin b.m) : ‖b.p j.val-base γ‖ ≤ (D+1)*mass b := by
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
  rw [← h₀,← Finset.sum_range_sub b.p j.val]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono j.isLt.le) (fun _ _ _ => norm_nonneg _)).trans ht)


/-- A replacement with the two input slots in their correct families.
The width bound is uniform in the number of collisions already processed. -/
structure Update (γ δ ε C : ℝ) (K : Set Point) (simple : Bool)
    {b : SlabData} {t : ℝ} {u v : Fin b.m} (hi : Incident b t u v)
    (h : RowOK γ δ K b) where
  E : WaveEvent
  A : WaveEvent.Result
  F : Fan
  data : Input simple (b.f u) (b.f v) E
  solve : WaveEvent.Solves γ C (b.p u.val) E A
  fan : F.Realizes γ δ K (b.p u.val) A
  width : F.row.n ≤ 2*cap ε δ+2
  d : Replace b t (splice hi h F)
  free : d.LocalSpeeds
  next : RowOK γ δ K d.row
  steps : ∀ j, d.localFront j = F.row.f j.val
  states : d.localState = F.row.p
  vel : d.velocity = speeds b u.val F

theorem Update.paid {hi : Incident b t u v'} {h : RowOK γ δ K b}
    (U : Update γ δ ε C K simple hi h) :
    mass U.d.row + (size (b.f u)+size (b.f v')) = mass b + U.F.row.mass ∧
    mass U.d.row ≤ mass b + U.E.charge U.A ∧
    U.E.charge U.A ≤ C*size (b.f u)*size (b.f v') := by
  have hl := h u
  rw [← hi.1] at hl
  obtain ⟨_,_,hx,hy,_⟩ := U.data.data hl (h v')
  have hc := U.solve.2.2.2
  have hg := output_mass U.solve
  rw [hx,hy] at hc hg
  have hm := mass_splice hi h U.d U.steps
  exact ⟨hm,by linarith only [hm,U.fan.mass,hg],hc⟩

theorem Update.isolated {hi : Incident b t u v'} {h : RowOK γ δ K b}
    (U : Update γ δ ε C K simple hi h) (hs : Stops b t) :
    U.d.Isolated ∧ ¬Tangled U.d.row t (slabPos b t u) := by
  have his := isolated_of_stop hs U.d
  exact ⟨his,by rw [U.d.coord u]; exact U.d.site_resolved his U.free⟩

/-- Single binary update from the row and a mass threshold, uniformly
for all mesh sizes. The solver flag is unrestricted. Auxiliary crossings
are resolved at the same scale as physical pairs. -/
theorem interaction (H : Box γ D ε K) (hK : IsCompact K) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
    ∀ {b : SlabData} {t δ : ℝ} {u v : Fin b.m} (hi : Incident b t u v)
      (h : RowOK γ δ K b), 0 < δ → b.p 0 = base γ → Monotone (slabPos b t) →
      mass b ≤ ρ → ∀ simple, Nonempty (Update γ δ ε C K simple hi h) := by
  obtain ⟨r,C,hr,hC,solve,hs⟩ := WaveEvent.exists_solver H.gas hK
  have hD := H.lip.1
  have hε := H.small
  let L := D+1+D*(2+C)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨min r (min 1 (D*ε/L)),C,by positivity,hC,?_⟩
  intro b t δ u v hi h hδ h₀ hm hb simple
  have hu := h u
  rw [← hi.1] at hu
  have hv := h v
  obtain ⟨E,he⟩ := input_exists hu.2.1 hv.2.2.1 hi.2.2 simple
  obtain ⟨hp,hq,hl,hr',heq⟩ := he.data hu hv
  have hlm (i : Fin b.m) : size (b.f i) ≤ mass b :=
    Finset.single_le_sum (fun j _ => (sizes (b.f j)).1) (Finset.mem_univ i)
  have h₁ := hl.trans_le (hlm u)
  have h₂ := hr'.trans_le (hlm v)
  have h₃ := le_min_iff.mp hb
  obtain ⟨h₄,h₅⟩ := le_min_iff.mp h₃.2
  let A := solve (b.p u.val) E
  have hsolve : WaveEvent.Solves γ C (b.p u.val) E A :=
    hs _ hp _ (h₁.trans h₃.1) (h₂.trans h₃.1)
  have hz := hsolve.1.trans heq
  have hm₀ := E.sizes.1.trans h₁
  have hc : E.charge A ≤ C*mass b :=
    hsolve.2.2.2.trans ((mul_le_of_le_one_right (mul_nonneg hC.le E.sizes.1)
      (h₂.trans h₄)).trans (mul_le_mul_of_nonneg_left h₁ hC.le))
  have htotal : |A.1.1|+|A.1.2.1|+|A.1.2.2| ≤ (2+C)*mass b := by
    linarith only [output_mass hsolve,h₁,h₂,hc,norm_nonneg A.2]
  let w := (D+1)*mass b/D
  have hw : 0 ≤ w := by unfold w; positivity
  have he' : D*w = (D+1)*mass b := mul_div_cancel₀ _ hD.ne'
  have hw' : w + (|A.1.1|+|A.1.2.1|+|A.1.2.2|) ≤ ε := by
    apply le_of_mul_le_mul_left _ hD
    have hh := (le_div_iff₀' hL).mp h₅
    unfold L at hh
    linarith only [hh,he',mul_le_mul_of_nonneg_left htotal hD.le]
  obtain ⟨F,hF,hwidth⟩ := Fan.exists_fan H hδ hw
    ((row_bound H h h₀ u).trans_eq he'.symm) hw' (by rwa [hz])
  have hv' := hF.valid
  rw [hz] at hv'
  obtain ⟨d,hfree,hnext,hfront,hstate,hvel⟩ := splice_fan hi hm h hv'
  exact ⟨⟨E,A,F,he,hsolve,hF,hwidth,d,hfree,hnext,hfront,hstate,hvel⟩⟩

end Glass.Interaction12

