import Paper.Sections.TransportBudget
import Paper.Sections.RunIncrement
import Paper.Sections.BalanceSmooth
import Paper.Sections.SourceBudget
import Paper.Sections.RateMeasure
import Paper.Sections.SweptCount
import Paper.Sections.BookCharges
import Endpoint12

/-! Both starred columns of (7.11) are averages. Routing uses the
interaction position x and the common step start τ in (8.2). A payer
receives its share of every kd charge with its own probability. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical NNReal Topology ContDiff
namespace Glass.Reverse12
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {H V h B w s x γ : ℝ} {φ : ℝ → ℝ}

structure JointBook (ι κ ν : Type) where
  w : κ → ℝ
  dest : ν
  D : ι → κ → ℝ
  ad : ι → κ → ℝ
  ak : ι → ν → ℝ
  kd : ν → κ → ℝ
  yad : ι → κ → ℝ
  yak : ι → ν → ℝ
  ykd : ν → κ → ℝ
  u : ι → ℝ

namespace JointBook

variable (P : JointBook ι κ ν)

def send : Labels ι κ ν → ℝ := sendSplit ld P.w

def rowAD (l : ι) (i : κ) : Labels ι κ ν → ℝ :=
  rowAllocation (atomSplit (la l)) P.send (atomSplit (ld i)) (atomSplit (lk P.dest))
    (P.D l i) (P.ad l i) (P.yad l i)

def rowAK (l : ι) (r : ν) : Labels ι κ ν → ℝ :=
  rowAllocation (atomSplit (la l)) P.send (atomSplit (lk r)) (atomSplit (lk r))
    0 (P.ak l r) (P.yak l r)

def gain (l : ι) := (∑ i, P.ad l i) + ∑ r, P.ak l r

def input (i : κ) := (∑ l, -(P.D l i * P.ad l i)) + ∑ r, P.kd r i
def birth (i : κ) := P.w i * ((∑ l, ∑ j, (1 + P.D l j) * P.ad l j) +
  ∑ l, ∑ r, P.ak l r)


def pay : Labels ι κ ν → ℝ := sendSplit la P.u

def distribute (r : ν) (i : κ) : Labels ι κ ν → ℝ :=
  rowAllocation P.pay (atomSplit (ld i)) (atomSplit (ld i)) (atomSplit (lk r))
    0 (P.kd r i) (P.ykd r i)

def amount (l : ι) := P.u l * (∑ r, ∑ i, -P.kd r i)

def jointRate (e : Labels ι κ ν) :=
  (∑ l, ∑ i, P.rowAD l i e) + (∑ l, ∑ r, P.rowAK l r e) +
    (∑ r, ∑ i, P.distribute r i e)

theorem left (l : ι) : P.jointRate (la l) = P.gain l - P.amount l := by
  simp [jointRate,distribute,amount,pay,gain,rowAD,
    rowAK,rowAllocation,send,sendSplit,atomSplit,la,ld,lk,
    ite_mul,mul_ite,Finset.sum_ite_irrel,Finset.sum_neg_distrib,← Finset.mul_sum]

theorem right (i : κ) : P.jointRate (ld i) = P.input i + P.birth i := by
  simp [jointRate,distribute,pay,input,birth,rowAD,
    rowAK,rowAllocation,send,sendSplit,atomSplit,la,ld,lk,
    ite_mul,mul_ite,Finset.sum_sub_distrib,Finset.sum_neg_distrib,← Finset.mul_sum]
  ring

theorem stationary (r : ν) : P.jointRate (lk r) =
    (if P.dest = r then ∑ l, ∑ i, P.yad l i else 0) +
      (∑ l, P.yak l r) + ∑ i, P.ykd r i := by
  simp [jointRate,distribute,pay,rowAD,rowAK,rowAllocation,
    send,sendSplit,atomSplit,la,ld,lk,ite_mul,Finset.sum_ite_irrel]

theorem amount_total (hu : FullSplit P.u) :
    (∑ l, P.amount l) = ∑ r, ∑ i, -P.kd r i := by
  simp only [amount,← Finset.sum_mul,hu.2,one_mul]

/-- The same candidate distribution can be pushed forward to the two
label sets, without injectivity assumptions on either enumeration. -/
def Paired : Prop :=
  ∃ (T : Type) (_ : Fintype T) (a : T → ι) (d : T → κ) (p : T → ℝ),
    FullSplit p ∧ P.u = sendSplit a p ∧ P.w = sendSplit d p

variable {P}
omit [Fintype ν] in
theorem Paired.full (h : P.Paired) : FullSplit P.u ∧ FullSplit P.w := by
  obtain ⟨_,_,a,d,p,hp,ha,hd⟩ := h
  rw [ha,hd]
  exact ⟨send_full a hp,send_full d hp⟩

structure JointRules (P : JointBook ι κ ν) (h B : ℝ)
    (a : ι → ℝ) (d : κ → ℝ) (k : ν → ℝ) (M : Labels ι κ ν → GasMatrix)
    (Tad : ι → κ → GasMatrix) (Tak : ι → ν → GasMatrix) (Tkd : ν → κ → GasMatrix) : Prop where
  weights : P.Paired
  flag : ∀ l i, P.D l i = 0 ∨ P.D l i = 1
  ad : ∀ l i, SolvedEntry h B 1 (a l) (d i) (P.D l i) (P.ad l i) (P.yad l i)
    (M (la l)) (sumColumn M P.send) (M (ld i)) (M (lk P.dest)) (Tad l i)
  ak : ∀ l r, SolvedEntry h B 1 (a l) (k r) 0 (P.ak l r) (P.yak l r)
    (M (la l)) (sumColumn M P.send) (sumColumn M P.send) (M (lk r)) (Tak l r)
  kd : ∀ r i, SolvedEntry h B (-1) (k r) (d i) 0 (P.kd r i) (P.ykd r i)
    (sumColumn M P.pay) (M (ld i)) (M (ld i)) (M (lk r)) (Tkd r i)

variable {a : ι → ℝ} {d : κ → ℝ} {k : ν → ℝ}
    {M : Labels ι κ ν → GasMatrix} {Tad : ι → κ → GasMatrix}
    {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}

theorem JointRules.costCell (hr : P.JointRules h B a d k M Tad Tak Tkd) :
    SolvedCell h B a d k P.jointRate := by
  have hs : SplitLaw P.send := (send_full ld hr.weights.full.2).law
  refine ⟨P.rowAD,P.rowAK,P.distribute,?_,?_,?_,fun _ => rfl⟩
  · exact fun l i => (hr.ad l i).solvedPair (atom_full _).law hs (atom_full _).law
      (atom_full _).law (hr.flag l i)
  · exact fun l r => (hr.ak l r).solvedPair (atom_full _).law hs (atom_full _).law
      (atom_full _).law (Or.inl rfl)
  · exact fun r i => (hr.kd r i).solvedPair (send_full la hr.weights.full.1).law (atom_full _).law
      (atom_full _).law (atom_full _).law (Or.inl rfl)

theorem JointRules.columnAD (hr : P.JointRules h B a d k M Tad Tak Tkd) (l : ι) (i : κ) :
    sumColumn M (P.rowAD l i) = Tad l i := by
  rw [rowAD,alloc_column,atom_column,atom_column,atom_column]
  exact (hr.ad l i).row_eq

theorem JointRules.columnAK (hr : P.JointRules h B a d k M Tad Tak Tkd) (l : ι) (r : ν) :
    sumColumn M (P.rowAK l r) = Tak l r := by
  rw [rowAK,alloc_column,atom_column,atom_column]
  -- The subtracted input column has coefficient D = 0 here.
  simpa only [rowColumn,zero_smul] using (hr.ak l r).row_eq

theorem JointRules.columnKD (hr : P.JointRules h B a d k M Tad Tak Tkd) (r : ν) (i : κ) :
    sumColumn M (P.distribute r i) = Tkd r i := by
  rw [distribute,alloc_column,atom_column,atom_column]
  exact (hr.kd r i).row_eq

theorem JointRules.column (hr : P.JointRules h B a d k M Tad Tak Tkd) :
    sumColumn M P.jointRate =
      (∑ l, ∑ i, Tad l i) + (∑ l, ∑ r, Tak l r) + (∑ r, ∑ i, Tkd r i) := by
  calc
    _ = sumColumn M (fun n => ∑ l, ∑ i, P.rowAD l i n) +
        sumColumn M (fun n => ∑ l, ∑ r, P.rowAK l r n) +
        sumColumn M (fun n => ∑ r, ∑ i, P.distribute r i n) := by
      simp only [sumColumn,jointRate,add_smul,Finset.sum_add_distrib]
    _ = _ := by
      rw [sumColumn_pair M P.rowAD,sumColumn_pair M P.rowAK,sumColumn_pair M P.distribute]
      simp only [hr.columnAD,hr.columnAK,hr.columnKD]

theorem JointRules.amount_nonneg (hr : P.JointRules h B a d k M Tad Tak Tkd)
    (hd : ∀ i, 0 ≤ d i) (hk : ∀ r, 0 ≤ k r) (l : ι) : 0 ≤ P.amount l := by
  apply mul_nonneg (hr.weights.full.1.1 l)
  refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun i _ => ?_
  simpa using (hr.kd r i).signed (Or.inr rfl) (hk r) (hd i)

theorem JointRules.amount_bound (hr : P.JointRules h B a d k M Tad Tak Tkd)
    (hh : 0 < h) (hB : 0 ≤ B) (hd : ∀ i, 0 ≤ d i) (hk : ∀ r, 0 ≤ k r) :
    (∑ l, P.amount l) ≤ 2*B/h * ((∑ r, k r) * ∑ i, d i) := by
  rw [amount_total _ hr.weights.full.1,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← mul_assoc,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (neg_le_abs _).trans ?_
  exact ((hr.kd r i).share (Or.inr rfl) (hk r) (hd i) rfl (Or.inl rfl)).bound
    hh hB (hk r) (hd i)

/-- A storage adapter for MeshRun.P. The old record is never used to solve
rows or to assign charges. Only its rate vector has mathematical meaning. -/
def register (P : JointBook ι κ ν) (j : ι) : CrossingBook ι κ ν where
  w := P.w
  dest := P.dest
  payer := fun _ => j
  D := P.D
  ad := P.ad
  ak := fun l r => P.ak l r + if P.dest = r then
    (if j = l then ∑ r, ∑ i, -P.kd r i else 0) - P.amount l else 0
  kd := P.kd
  yad := P.yad
  yak := P.yak
  ykd := P.ykd

theorem register_rate (hu : FullSplit P.u) (j : ι) :
    (P.register j).rate = P.jointRate := by
  funext n
  rcases n with (l|i)|r
  · change (P.register j).rate (la l) = P.jointRate (la l)
    rw [CrossingBook.rate_a,left]
    simp only [CrossingBook.gain,CrossingBook.charge,register,gain,
      Finset.sum_add_distrib,Finset.sum_ite_irrel,Finset.sum_const_zero]
    simp
    split <;> ring
  · change (P.register j).rate (ld i) = P.jointRate (ld i)
    rw [CrossingBook.rate_d,right]
    have hx : (∑ l, ∑ r, (P.register j).ak l r) = ∑ l, ∑ r, P.ak l r := by
      simp [register,Finset.sum_add_distrib,Finset.sum_sub_distrib,P.amount_total hu]
    simp only [CrossingBook.birth,hx]
    rfl
  · change (P.register j).rate (lk r) = P.jointRate (lk r)
    rw [CrossingBook.rate_k,stationary]
    rfl

end JointBook

namespace Weighted

variable {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {Q : JointBook ι κ ν} {c : ν → ℝ} {τ : ℝ}

/-- For a zero-mass ordinary label its trajectory before launch can
be a virtual continuation. Only the start point enters the weights. -/
structure Shapes (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (c : ν → ℝ) (φ : ℝ → ℝ) (w : ℝ) : Prop where
  kernel : IsLeafKernel φ
  small : w ∈ Ioc (0:ℝ) (1/16)
  left : ∀ l, AcousticBand H (-1) (a.X l) ∧ a.φ l = leafShape φ (w^5)
  right : ∀ i, AcousticBand H 1 (d.X i) ∧ d.φ i = leafShape φ (w^5)
  stationary : ∀ r, k.m r 0 = 0 ∧ k.φ r = leafShape φ (2*w) ∧ ∀ s ∈ Icc 0 H, k.X r s = c r

variable {T : Type} [Fintype T]

/-- Proportional allocation (8.2); the clearance factor is evaluated
at the same step start as the two paired centres. -/
def raw (x w : ℝ) (y clearance : T → ℝ) (j : T) :=
  if |x-y j| ≤ √w then clearance j else 0

def prob (x w : ℝ) (y clearance : T → ℝ) (j : T) :=
  raw x w y clearance j / ∑ v, raw x w y clearance v

theorem prob_full {y clearance : T → ℝ} (hc : ∀ j, 0 ≤ clearance j)
    (hp : 0 < ∑ v, raw x w y clearance v) : FullSplit (prob x w y clearance) := by
  constructor
  · intro j
    apply div_nonneg _ hp.le
    unfold raw
    split
    · exact hc j
    · exact le_rfl
  · unfold prob
    rw [← Finset.sum_div,div_self hp.ne']

omit [Fintype ι] in
theorem prob_support {y clearance : T → ℝ} {A : T → ι} {X : ι → ℝ}
    (he : ∀ j, X (A j) = y j) (l : ι)
    (hl : sendSplit A (prob x w y clearance) l ≠ 0) : |x-X l| ≤ √w := by
  by_contra! h
  apply hl
  apply Finset.sum_eq_zero
  intro j _
  by_cases ha : A j = l
  · have hz := he j
    rw [ha] at hz
    simp [prob,raw,← hz,not_le.mpr h]
  · simp [atomSplit,ha]

structure Step (a : TrialBand ι .a H) (d : TrialBand κ .d H)
    (Q : JointBook ι κ ν) (c : ν → ℝ) (w s x : ℝ) : Prop where
  dest : (∑ l, ∑ i, Q.yad l i) ≠ 0 → |x-c Q.dest| ≤ w/2
  start : ((∃ l, Q.amount l ≠ 0) ∨ ∃ i, Q.birth i ≠ 0) →
    ∃ τ ∈ Icc 0 H, s ∈ Ico τ (τ+w) ∧
      (∀ l, Q.amount l ≠ 0 → |x-a.X l τ| ≤ √w) ∧
      (∀ i, Q.birth i ≠ 0 → |x-d.X i τ| ≤ √w)

theorem paired_step {y clearance : T → ℝ} (A : T → ι) (D : T → κ)
    (ha : ∀ j, a.X (A j) τ = y j) (hd : ∀ j, d.X (D j) τ = y j)
    (ht : τ ∈ Icc 0 H) (hs : s ∈ Ico τ (τ+w)) (hc : ∀ j, 0 ≤ clearance j)
    (hp : 0 < ∑ v, raw x w y clearance v)
    (hu : Q.u = sendSplit A (prob x w y clearance))
    (hv : Q.w = sendSplit D (prob x w y clearance))
    (hx : |x-c Q.dest| ≤ w/2) : Q.Paired ∧ Step a d Q c w s x := by
  refine ⟨⟨T,inferInstance,A,D,_,prob_full hc hp,hu,hv⟩, fun _ => hx,
    fun _ => ⟨τ,ht,hs,?_,?_⟩⟩
  · intro l hl
    apply prob_support (A := A) (clearance := clearance) (X := fun l => a.X l τ) ha l
    rw [← hu]
    exact left_ne_zero_of_mul hl
  · intro i hi
    apply prob_support (A := D) (clearance := clearance) (X := fun i => d.X i τ) hd i
    rw [← hv]
    exact left_ne_zero_of_mul hi

omit [Fintype ι] [Fintype κ] [Fintype ν] in
theorem Shapes.shape_support (hm : Shapes a d k c φ w)
    (t : ℝ) (n : Labels ι κ ν) (y : ℝ) (hy : bandsShape a d k t n y ≠ 0) :
    |y - bandsCenter a d k t n| < 2*w := by
  have hw := hm.small.1
  have hw' : w^5 ≤ w := pow_le_of_le_one hw.le (by linarith [hm.small.2]) (by decide)
  apply lt_of_not_ge
  intro hfar
  apply hy
  rcases n with (l|i)|r <;> simp only [bandsCenter,bandsShape,Sum.elim_inl,Sum.elim_inr] at *
  · rw [(hm.left l).2]
    exact leafShape_zero hm.kernel (by positivity) (by linarith)
  · rw [(hm.right i).2]
    exact leafShape_zero hm.kernel (by positivity) (by linarith)
  · rw [(hm.stationary r).2.1]
    exact leafShape_zero hm.kernel (by positivity) hfar

private theorem small_width (hw : w ∈ Ioc (0:ℝ) (1/16)) : 4*w ≤ √w :=
  Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left hw.2 hw.1.le])


theorem Shapes.rate_center (hm : Shapes a d k c φ w)
    {M : Labels ι κ ν → GasMatrix} {Tad : ι → κ → GasMatrix}
    {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}
    (he : Q.JointRules h B (a.labelDensity s x) (d.labelDensity s x) (k.labelDensity s x)
      M Tad Tak Tkd)
    (hg : Step a d Q c w s x) (hs : s ∈ Icc 0 H)
    (n : Labels ι κ ν) (hn : Q.jointRate n ≠ 0) :
    |x - bandsCenter a d k s n| ≤ 3*√w := by
  by_contra! hfar
  have hw := hm.small.1
  have hsmall := small_width hm.small
  have hzero : bandsShape a d k s n x = 0 := by
    by_contra hz
    linarith only [hm.shape_support s n x hz,hsmall,hw,hfar]
  have ha := a.density_pos hs x
  have hd := d.density_pos hs x
  have hk := k.density_pos hs x
  rcases n with (l|i)|r
  · change a.φ l (x-a.X l s) = 0 at hzero
    change 3*√w < |x-a.X l s| at hfar
    have hz : ¬ 0 < a.labelDensity s x l := by simp [TrialBand.labelDensity,hzero]
    have had (j : κ) : Q.ad l j = 0 := by
      by_contra h
      exact hz ((he.ad l j).inputs_pos (Or.inl rfl) (ha l) (hd j) (Or.inl h)).1
    have hak (j : ν) : Q.ak l j = 0 := by
      by_contra h
      exact hz ((he.ak l j).inputs_pos (Or.inl rfl) (ha l) (hk j) (Or.inl h)).1
    have hpay : Q.amount l = 0 := by
      by_contra h
      obtain ⟨t,ht,hstep,hl,_⟩ := hg.start (Or.inl ⟨l,h⟩)
      have hx := abs_le.mp (hl l h)
      have hv := acoustic_secants (a.lip l) (hm.left l).1 ht hs hstep.1
      exact hfar.not_ge (abs_le.mpr ⟨by linarith [hv.2,hstep.2,hx.1],
        by linarith [hv.1,hstep.1,hx.2]⟩)
    apply hn
    rw [show Sum.inl (Sum.inl l) = (la l : Labels ι κ ν) from rfl, JointBook.left]
    simp [JointBook.gain,had,hak,hpay]
  · change d.φ i (x-d.X i s) = 0 at hzero
    change 3*√w < |x-d.X i s| at hfar
    have hz : ¬ 0 < d.labelDensity s x i := by simp [TrialBand.labelDensity,hzero]
    have had (l : ι) : Q.ad l i = 0 := by
      by_contra h
      exact hz ((he.ad l i).inputs_pos (Or.inl rfl) (ha l) (hd i) (Or.inl h)).2
    have hkd (r : ν) : Q.kd r i = 0 := by
      by_contra h
      exact hz ((he.kd r i).inputs_pos (Or.inr rfl) (hk r) (hd i) (Or.inl h)).2
    have hbirth : Q.birth i = 0 := by
      by_contra h
      obtain ⟨t,ht,hstep,_,hi⟩ := hg.start (Or.inr ⟨i,h⟩)
      have hx := abs_le.mp (hi i h)
      have hv := acoustic_secants (d.lip i) (hm.right i).1 ht hs hstep.1
      exact hfar.not_ge (abs_le.mpr ⟨by linarith [hv.2,hstep.1,hx.1],
        by linarith [hv.1,hstep.2,hx.2]⟩)
    apply hn
    rw [show Sum.inl (Sum.inr i) = (ld i : Labels ι κ ν) from rfl, JointBook.right]
    simp [JointBook.input,had,hkd,hbirth]
  · change k.φ r (x-k.X r s) = 0 at hzero
    change 3*√w < |x-k.X r s| at hfar
    have hz : ¬ 0 < k.labelDensity s x r := by simp [TrialBand.labelDensity,hzero]
    have hak (l : ι) : Q.yak l r = 0 := by
      by_contra h
      exact hz ((he.ak l r).inputs_pos (Or.inl rfl) (ha l) (hk r) (Or.inr h)).2
    have hkd (i : κ) : Q.ykd r i = 0 := by
      by_contra h
      exact hz ((he.kd r i).inputs_pos (Or.inr rfl) (hk r) (hd i) (Or.inr h)).1
    have hdest : (if Q.dest = r then ∑ l, ∑ i, Q.yad l i else 0) = 0 := by
      split
      next heq =>
        by_contra h
        rw [(hm.stationary r).2.2 s hs,← heq] at hfar
        linarith only [hfar,hg.dest h,hw,hsmall]
      · rfl
    apply hn
    rw [show Sum.inr r = (lk r : Labels ι κ ν) from rfl, JointBook.stationary]
    simp [hdest,hak,hkd]



section Physical

variable {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {H₀ : ℝ → ℝ}
    {r : Fin (10*N) ≃ ν} {S : Finset κ} {t : ℝ} {y : ν → ℝ}

structure Targets (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (r : Fin (10*N) ≃ ν) (t x : ℝ) (Tad : Fin L → κ → GasMatrix)
    (Tak : Fin L → ν → GasMatrix) (Tkd : ν → κ → GasMatrix) : Prop where
  ad : ∀ l i, Tad l i = runMixB γ F t x (la l) (ld i)
  kd : ∀ v i, Tkd v i = runMixB γ F t x (lk v) (ld i)
  ak : ∀ u l, Tak l (r u) = runMixB γ F t x (la l) (lk (r u)) -
    clipBall (paidRadius γ F r u l t x) (cellCorrection γ F.a F.U H₀ N u l t x)

/-- The controls below prescribe a solved row at every active point.
This does not yet assert the existence of any fixed point. -/
def PhysicalRows (γ h B : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (r : Fin (10*N) ≃ ν) (S : Finset κ) (y : ν → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∃ Q : JointBook (Fin L) κ ν, ∃ Tad Tak Tkd,
    (F.P t x).rate = Q.jointRate ∧
    Q.JointRules h B (F.a.labelDensity t x) (F.d.labelDensity t x)
      (F.k.labelDensity t x) (meshColumns γ F H₀ S t) Tad Tak Tkd ∧
    Step F.a F.d Q y (meshWidth 0 N) t x ∧
    (x ∈ Ioo (0:ℝ) 1 → Targets γ F H₀ r t x Tad Tak Tkd)

theorem PhysicalRows.cost (hp : PhysicalRows γ h B F H₀ r S y) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, SolvedCell h B
      (F.a.labelDensity t x) (F.d.labelDensity t x) (F.k.labelDensity t x) (F.P t x).rate := by
  filter_upwards [hp] with t ht
  filter_upwards [ht] with x hx
  obtain ⟨_,_,_,_,he,hr,_⟩ := hx
  rw [he]
  exact hr.costCell

theorem PhysicalRows.support (hp : PhysicalRows γ h B F H₀ r S y)
    (hm : Shapes F.a F.d F.k y φ (meshWidth 0 N)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l, (F.P t x).rate l ≠ 0 →
      |x - bandsCenter F.a F.d F.k t l| ≤ 4*√(meshWidth 0 N) := by
  filter_upwards [hp,ae_restrict_mem measurableSet_Icc] with t ht hs
  filter_upwards [ht] with x hx
  obtain ⟨_,_,_,_,he,hr,hstep,_⟩ := hx
  rw [he]
  exact fun l hl => (hm.rate_center hr hstep hs l hl).trans
    (by linarith [Real.sqrt_nonneg (meshWidth 0 N)])

theorem PhysicalRows.residual (hp : PhysicalRows γ h B F H₀ r S y) :
    ∀ᵐ t ∂dx H, ∀ᵐ x ∂dx 1, ‖rateError γ F H₀ S t x‖ ≤
      meshProjection γ F H₀ r (t,x) := by
  unfold dx
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hp] with t ht
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae ht] with x hx ha
  obtain ⟨Q,Tad,Tak,Tkd,hr,he,_,hact⟩ := ha
  have hs := hact hx
  let M := meshColumns γ F H₀ S t
  change ‖sumColumn M (F.P t x).rate - (runMixSum γ F t x -
      ∑ u, ∑ l, cellCorrection γ F.a F.U H₀ N u l t x)‖ ≤
    ∑ u, projectionTotal (paidRadius γ F r u) (cellCorrection γ F.a F.U H₀ N u) t x
  let E := fun u l => Tak l (r u) - (runMixB γ F t x (la l) (lk (r u)) -
    cellCorrection γ F.a F.U H₀ N u l t x)
  have heq : sumColumn M (F.P t x).rate - (runMixSum γ F t x -
      ∑ u, ∑ l, cellCorrection γ F.a F.U H₀ N u l t x) = ∑ u, ∑ l, E u l := by
    unfold M
    rw [hr,he.column,runMixSum]
    simp only [E,hs.ad,hs.kd,Finset.sum_sub_distrib]
    rw [Equiv.sum_comp r (fun k => ∑ l, Tak l k),
      Equiv.sum_comp r (fun k => ∑ l, runMixB γ F t x (la l) (lk k)),
      Finset.sum_comm (f := fun k l => Tak l k),
      Finset.sum_comm (f := fun k l => runMixB γ F t x (la l) (lk k))]
    abel
  rw [heq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ => ?_)
  unfold E
  rw [hs.ak,sub_sub_sub_cancel_left]
  rfl


local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

theorem rateError_measurable (ho : F.Observables γ) (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hm : ∀ l, Measurable (fun z : ℝ × ℝ => (F.P z.1 z.2).rate l)) (S : Finset κ) :
    Measurable (Function.uncurry (rateError γ F H₀ S)) := by
  have hcol := ho.meshColumns_measurable hg hc S
  unfold Function.uncurry rateError
  apply Measurable.sub
  · exact Finset.measurable_fun_sum _ fun e _ =>
      (hm e).smul ((hcol e).comp measurable_fst)
  · exact ho.runMixSum_measurable.sub (Finset.measurable_fun_sum _ fun u _ =>
      Finset.measurable_fun_sum _ fun l _ => ho.cellCorrection_measurable hg hc u l)


end Physical

variable {P : ℝ → ℝ → CrossingBook ι κ ν}

structure Spend (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (P : ℝ → ℝ → CrossingBook ι κ ν) (h B : ℝ) : Prop where
  rows : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, SolvedCell h B
      (a.labelDensity t x) (d.labelDensity t x) (k.labelDensity t x) (P t x).rate
  ba : a.Balances (spaceRate P ∘ la)
  bd : d.Balances (spaceRate P ∘ ld)
  bk : k.Balances (spaceRate P ∘ lk)
  rate : ∀ n, Integrable (fun z : ℝ × ℝ => (P z.1 z.2).rate n)
    ((volume.restrict (Icc 0 H)).prod volume)

theorem spend_of_rows
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, SolvedCell h B
      (a.labelDensity t x) (d.labelDensity t x) (k.labelDensity t x) (P t x).rate)
    (hh : 0 < h) (hB : 0 ≤ B)
    (ba : a.Balances (spaceRate P ∘ la)) (bd : d.Balances (spaceRate P ∘ ld))
    (bk : k.Balances (spaceRate P ∘ lk))
    (hm : ∀ l, Measurable (fun z : ℝ × ℝ => (P z.1 z.2).rate l)) :
    Spend a d k P h B := by
  refine ⟨hr,ba,bd,bk,fun n => ?_⟩
  · apply integrable_of_iterated_bound (hm n).aestronglyMeasurable
      ((((a.band_product_integrable d).add (a.band_product_integrable k)).add
        (k.band_product_integrable d)).const_mul (spendCoeff h B))
    filter_upwards [hr,ae_restrict_mem measurableSet_Icc] with t ht ht'
    filter_upwards [ht] with x hx
    have hcost := hx.cost hh hB (a.density_pos ht' x)
      (d.density_pos ht' x) (k.density_pos ht' x)
    exact (Finset.single_le_sum (f := fun j => |(P t x).rate j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ n)).trans hcost

theorem Spend.total (ht : Spend a d k P h B)
    (hV : 0 < V) (hh : 0 < h) (hB : 0 ≤ B) (hs : 24*spendCoeff h B*V < 1)
    (h₀ : a.total 0 + d.total 0 + k.total 0 ≤ V) :
    ∀ t ∈ Icc 0 H, a.total t + d.total t + k.total t ≤ V + 24*spendCoeff h B*V^2 := by
  apply TrialBand.trial_mass_of_solved a d k
    (fa := fun l t x => (P t x).rate (la l))
    (fd := fun i t x => (P t x).rate (ld i))
    (fk := fun r t x => (P t x).rate (lk r))
    ht.ba ht.bd ht.bk hV hh hB hs h₀
  intro t hmem _
  apply ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hmem.2)
  have hi : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ n, Integrable (fun x => (P s x).rate n) :=
    ae_all_iff.mpr fun n => (ht.rate n).prod_right_ae
  filter_upwards [hi, ht.rows] with s hsi hr
  refine ⟨fun l => hsi (la l),fun i => hsi (ld i),fun r => hsi (lk r),?_⟩
  filter_upwards [hr] with x hx
  have he : Sum.elim (Sum.elim (fun l => (P s x).rate (la l)) (fun i => (P s x).rate (ld i)))
      (fun r => (P s x).rate (lk r)) = (P s x).rate := by
    funext n
    rcases n with (l|i)|r <;> rfl
  rw [he]
  exact hx


theorem Spend.rate_slices (ht : Spend a d k P h B) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ e, Integrable (fun x => (P t x).rate e) :=
  ae_all_iff.mpr fun e => (ht.rate e).prod_right_ae

theorem Spend.rateTotal_integrable (ht : Spend a d k P h B) :
    IntegrableOn (rateTotal P) (Icc 0 H) :=
  integrable_finsetSum _ fun e _ => (ht.rate e).abs.integral_prod_left

theorem Spend.rateTotal_le (ht : Spend a d k P h B) (hh : 0 < h) (hB : 0 ≤ B) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), rateTotal P t ≤
      spendCoeff h B * (a.overlap d t + a.overlap k t + k.overlap d t) := by
  filter_upwards [ht.rate_slices,ht.rows,ae_restrict_mem measurableSet_Icc,
    (a.band_product_integrable d).prod_right_ae,
    (a.band_product_integrable k).prod_right_ae,
    (k.band_product_integrable d).prod_right_ae] with t hi hr hm iad iak ikd
  have he := integral_mono_ae
    (integrable_finsetSum Finset.univ fun e _ => (hi e).abs)
    (((iad.add iak).add ikd).const_mul (spendCoeff h B)) (by
      filter_upwards [hr] with x hx
      exact hx.cost hh hB (a.density_pos hm x) (d.density_pos hm x)
        (k.density_pos hm x))
  rw [integral_finsetSum _ (fun e _ => (hi e).abs),integral_const_mul,
    integral_add' (iad.add iak) ikd,integral_add' iad iak] at he
  exact he

theorem Spend.rate_integral (ht : Spend a d k P h B)
    (hb : TrialBand.BandBounds a d k V) (hh : 0 < h) (hB : 0 ≤ B) :
    (∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ e, Integrable (fun x => (P t x).rate e)) ∧
    IntegrableOn (rateTotal P) (Icc 0 H) ∧
    (∫ t in Icc 0 H, rateTotal P t) ≤ 24 * spendCoeff h B * V^2 := by
  refine ⟨ht.rate_slices,ht.rateTotal_integrable,?_⟩
  have iad := a.overlap_integrable d
  have iak := a.overlap_integrable k
  have ikd := k.overlap_integrable d
  have he := integral_mono_ae ht.rateTotal_integrable
    (((iad.add iak).add ikd).const_mul (spendCoeff h B)) (ht.rateTotal_le hh hB)
  rw [integral_const_mul,integral_add' (iad.add iak) ikd,integral_add' iad iak] at he
  have hs : 0 ≤ spendCoeff h B := by unfold spendCoeff; positivity
  exact he.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add hb.ad hb.ak) hb.kd)
    hs).trans_eq (by ring))


theorem Spend.rate_bound (ht : Spend a d k P h B) (hh : 0 < h) (hB : 0 ≤ B) :
    ∃ C : ℝ≥0, ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ e, |spaceRate P e t| ≤ C := by
  obtain ⟨A₁,ha⟩ := a.overlap_bounded d
  obtain ⟨A₂,hb⟩ := a.overlap_bounded k
  obtain ⟨A₃,hc⟩ := k.overlap_bounded d
  refine ⟨(spendCoeff h B * (A₁+A₂+A₃)).toNNReal,?_⟩
  filter_upwards [ht.rateTotal_le hh hB,ha,hb,hc] with t hr ha' hb' hc'
  intro e
  have hs : 0 ≤ spendCoeff h B := by unfold spendCoeff; positivity
  have he : |spaceRate P e t| ≤ ∫ x, |(P t x).rate e| := by
    simpa only [spaceRate,Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x => (P t x).rate e) (μ := volume)
  have hme : (∫ x, |(P t x).rate e|) ≤ rateTotal P t :=
    Finset.single_le_sum (f := fun i => ∫ x, |(P t x).rate i|)
      (fun _ _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ e)
  exact ((he.trans hme).trans hr).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add ha' hb') hc') hs).trans (Real.le_coe_toNNReal _))

theorem Spend.mass_lipschitz (ht : Spend a d k P h B)
    (hH : 0 ≤ H) (hh : 0 < h) (hB : 0 ≤ B) :
    ∃ C : ℝ≥0, (∀ l, LipschitzOnWith C (a.m l) (Icc 0 H)) ∧
      (∀ i, LipschitzOnWith C (d.m i) (Icc 0 H)) ∧
      ∀ r, LipschitzOnWith C (k.m r) (Icc 0 H) := by
  obtain ⟨C,hC⟩ := ht.rate_bound hh hB
  exact ⟨C,fun l => a.balance_lipschitz ht.ba hH l (hC.mono fun _ hu => hu (la l)),
    fun i => d.balance_lipschitz ht.bd hH i (hC.mono fun _ hu => hu (ld i)),
    fun r => k.balance_lipschitz ht.bk hH r (hC.mono fun _ hu => hu (lk r))⟩


theorem Spend.smooth_labels (ht : Spend a d k P h B) (hH : 0 ≤ H)
    (hh : 0 < h) (hB : 0 ≤ B) (hm : Shapes a d k c φ w) :
    a.SmoothLabels ∧ d.SmoothLabels ∧ k.SmoothLabels := by
  obtain ⟨C,ha,hd,hk⟩ := ht.mass_lipschitz hH hh hB
  exact ⟨a.smooth_of_shape ha hm.kernel (w := w^5) (fun l => (hm.left l).2),
    d.smooth_of_shape hd hm.kernel (w := w^5) (fun i => (hm.right i).2),
    k.smooth_of_shape hk hm.kernel (w := 2*w) (fun r => (hm.stationary r).2.1)⟩



section Evolution
open Function
variable {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {H₀ : ℝ → ℝ}
    {S : Finset κ} {t C K : ℝ} {y : ν → ℝ} {p : State}

private theorem blend_vanish {ι : Type} [Fintype ι] {ε x : ℝ} {p : ι → ι → ℝ}
    {f : ι → ℝ → ℝ} {m : ι → ℝ} {l : ι}
    (hl : f l x = 0) (h : ∀ i, p i l ≠ 0 → f i x = 0) :
    blendColumn γ ε p f m l x = 0 := by
  rw [blendColumn,hl,zero_smul,zero_add]
  apply Finset.sum_eq_zero
  intro i _
  by_cases he : p i l = 0
  · rw [he,mul_zero,zero_smul]
  rw [h i he,mul_zero,zero_mul,zero_smul]

omit [Fintype ν] in
theorem Shapes.spatial_radius
    (hm : Shapes F.a F.d F.k c φ (meshWidth 0 N))
    (hc : IsCutProfile H₀) (hs : SharedSpeed F.a H₀ (meshWidth 0 N)) (S : Finset κ) :
    ∀ t ∈ Icc 0 H, ∀ e x, spatialColumn γ F H₀ S t e x ≠ 0 →
      |x - bandsCenter F.a F.d F.k t e| ≤ 2*meshWidth 0 N := by
  intro t ht e x hn
  by_contra! hfar
  have hshape : bandsShape F.a F.d F.k t e x = 0 := by
    by_contra hz
    exact hfar.not_ge (hm.shape_support t e x hz).le
  apply hn
  have hz : baseDensity γ F H₀ S t e x = 0 := by
    rcases e with (l|i)|r
    · change F.a.φ l (x-F.a.X l t) = 0 at hshape
      change 2*meshWidth 0 N < |x-F.a.X l t| at hfar
      simp only [baseDensity,Sum.elim_inl]
      apply blend_vanish
      · exact hshape
      intro i hi
      have h₀ : 0 ≤ groupWeight H₀ (meshWidth 0 N) (fun j => F.a.X j 0) t i l := by
        unfold groupWeight cutArray
        split
        · exact zero_le_one
        exact (cutWeight_range hc _ _ _).1
      have hp := h₀.lt_of_ne (Ne.symm hi)
      have hd := F.a.group_distance hc hm.small.1 ht hs.1 hs.2.1 hp (hs.2.2 i l)
      rw [(hm.left i).2]
      apply leafShape_zero hm.kernel (pow_pos hm.small.1 5)
      have hw : meshWidth 0 N ^ 5 ≤ meshWidth 0 N :=
        pow_le_of_le_one hm.small.1.le (by linarith [hm.small.2]) (by decide)
      have htri := abs_sub_le x (F.a.X i t) (F.a.X l t)
      rw [abs_sub_comm (F.a.X i t)] at htri
      linarith only [hfar,hd,hw,htri,hm.small.1]
    · change F.d.φ i (x-F.d.X i t) = 0 at hshape
      simp only [baseDensity,Sum.elim_inl,Sum.elim_inr]
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi]
        apply blend_vanish
        · exact hshape
        intro j hj
        by_cases he : j = i
        · subst j
          exact hshape
        exact (hj (ite_eq_right he)).elim
      rw [ite_eq_right hi,hshape,zero_smul]
    · change F.k.φ r (x-F.k.X r t) = 0 at hshape
      simp only [baseDensity,Sum.elim_inr,hshape,zero_smul]
  simp only [spatialColumn,hz,mul_zero,zero_mul]

private theorem radius_scale (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) :
    2*meshWidth 0 N ≤ √(meshWidth 0 N) :=
  Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left hw.2 hw.1.le])

omit [Fintype ν] in
theorem Shapes.column_support
    (hm : Shapes F.a F.d F.k c φ (meshWidth 0 N))
    (hc : IsCutProfile H₀) (hs : SharedSpeed F.a H₀ (meshWidth 0 N)) (S : Finset κ) :
    ∀ t ∈ Icc 0 H, ∀ e x, spatialColumn γ F H₀ S t e x ≠ 0 →
      |x - bandsCenter F.a F.d F.k t e| ≤ 4*√(meshWidth 0 N) := by
  intro t ht e x hx
  exact (hm.spatial_radius (F := F) hc hs S t ht e x hx).trans
    ((radius_scale hm.small).trans (by linarith [Real.sqrt_nonneg (meshWidth 0 N)]))


theorem paired_fixed_evolution (ht : t ∈ Ioo 0 H)
    (hm : ∀ i, HasDerivAt (F.k.m i) (spaceRate F.P (lk i) t) t)
    (hb : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hp : Shapes F.a F.d F.k c φ w)
    (H₀ : ℝ → ℝ) (S : Finset κ) (x : ℝ) :
    let A := fun s => mixR (F.k.labelDensity s x) (fun i => F.R s (lk i))
    let B := fun y => mixPhi (F.k.labelDensity t y) (fun i => F.v t (lk i))
      (fun i => F.R t (lk i))
    DifferentiableAt ℝ A t ∧ DifferentiableAt ℝ B x ∧
      deriv A t + deriv B x =
        ∑ i, spaceRate F.P (lk i) t • baseDensity γ F H₀ S t (lk i) x := by
  intro A B
  have ht' := Ioo_subset_Icc_self ht
  have hd (i : ν) : HasDerivAt (fun s => F.k.labelDensity s x i • F.R s (lk i))
      (spaceRate F.P (lk i) t • baseDensity γ F H₀ S t (lk i) x) t := by
    change HasDerivAt _ (spaceRate F.P (lk i) t •
      (F.k.φ i (x-F.k.X i t) • gasGenerator γ 0 (-1) 0)) t
    rw [(hp.stationary i).2.2 t ht',smul_smul]
    refine (((hm i).mul_const (F.k.φ i (x-c i))).smul_const
      (gasGenerator γ 0 (-1) 0)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    simp only [TrialBand.labelDensity,(hp.stationary i).2.2 s hs,(hb.fixed s hs i).1]
  have hA : HasDerivAt A (∑ i, spaceRate F.P (lk i) t • baseDensity γ F H₀ S t (lk i) x) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hd i
  have he : B = fun _ => 0 := by
    funext y
    simp [B,mixPhi,fun i => (hb.fixed t ht' i).2]
  have hB : HasDerivAt B 0 x := he.symm ▸ hasDerivAt_const x (0 : GasMatrix)
  exact ⟨hA.differentiableAt,hB.differentiableAt,by rw [hA.deriv,hB.deriv,add_zero]⟩


theorem paired_field_evolution (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hb : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hp : Shapes F.a F.d F.k y φ (meshWidth 0 N))
    (hr : MeshGenerators γ F H₀ S) (ht : t ∈ Ioo 0 H)
    (hm : MassFlow F t) (hv : CenterFlow F t) (x : ℝ) :
    DifferentiableAt ℝ (fun s => runR F s x) t ∧ DifferentiableAt ℝ (runPhi F t) x ∧
    matrixTime (runR F) t x + matrixSpace (runPhi F) t x =
      (∑ e, spaceRate F.P e t • baseDensity γ F H₀ S t e x) +
      ∑ l, F.a.labelDensity t x l • cutSlope γ F.a H₀ (meshWidth 0 N) t l := by
  have hd := (leafShape_smooth hp.kernel ((meshWidth 0 N)^5)).differentiable (by simp)
  obtain ⟨ha,ha',ea⟩ := left_evolution (F := F) hg hc ht hm.1 hv.1
    (fun i => (hp.left i).2.symm ▸ hd) hr.left S x
  obtain ⟨hd,hd',ed⟩ := right_evolution (F := F) hg ht hm.2.1 hv.2
    (fun i => (hp.right i).2.symm ▸ hd) hr.right H₀ x
  obtain ⟨hk,hk',ek⟩ := paired_fixed_evolution (F := F) ht hm.2.2 hb hp H₀ S x
  have hR := (ha.hasDerivAt.add hd.hasDerivAt).add hk.hasDerivAt
  have hΦ := (ha'.hasDerivAt.add hd'.hasDerivAt).add hk'.hasDerivAt
  unfold matrixTime matrixSpace
  rw [show runPhi F t = fun y => mixPhi (fun e => bandsQ F.a F.d F.k t e y) (F.v t) (F.R t)
    from rfl]
  simp only [runR,mixR,mixPhi,Fintype.sum_sum_type]
  refine ⟨hR.differentiableAt,hΦ.differentiableAt,?_⟩
  refine (congrArg₂ (· + ·) hR.deriv hΦ.deriv).trans ?_
  rw [add_add_add_comm]
  conv_lhs => lhs; rw [add_add_add_comm]
  simp only [la,ld,lk] at ea ed ek ⊢
  rw [ea,ed,ek]
  abel


theorem paired_runPhi_smooth (hp : Shapes F.a F.d F.k y φ (meshWidth 0 N)) (t : ℝ) :
    ContDiff ℝ ∞ (runPhi F t) := by
  have hs (e : Labels (Fin L) κ ν) : ContDiff ℝ ∞ (bandsQ F.a F.d F.k t e) := by
    rcases e with (l|i)|r
    · change ContDiff ℝ ∞ (fun x => F.a.m l t * F.a.φ l (x-F.a.X l t))
      rw [(hp.left l).2]
      exact contDiff_const.mul ((leafShape_smooth hp.kernel _).comp (contDiff_id.sub contDiff_const))
    · change ContDiff ℝ ∞ (fun x => F.d.m i t * F.d.φ i (x-F.d.X i t))
      rw [(hp.right i).2]
      exact contDiff_const.mul ((leafShape_smooth hp.kernel _).comp (contDiff_id.sub contDiff_const))
    · change ContDiff ℝ ∞ (fun x => F.k.m r t * F.k.φ r (x-F.k.X r t))
      rw [(hp.stationary r).2.1]
      exact contDiff_const.mul ((leafShape_smooth hp.kernel _).comp (contDiff_id.sub contDiff_const))
  exact ContDiff.sum (fun e _ => (contDiff_const.mul (hs e)).smul contDiff_const)

theorem paired_field_continuous (hp : Shapes F.a F.d F.k y φ (meshWidth 0 N))
    (ht : t ∈ Icc 0 H) (H₀ : ℝ → ℝ) (S : Finset κ) :
    Continuous (matrixSpace (runPhi F) t) ∧
    Continuous (fun x => (∑ e, spaceRate F.P e t • baseDensity γ F H₀ S t e x) +
      ∑ l, F.a.labelDensity t x l • cutSlope γ F.a H₀ (meshWidth 0 N) t l) := by
  refine ⟨(paired_runPhi_smooth (F := F) hp t).continuous_deriv (by simp),?_⟩
  apply Continuous.add
  · exact continuous_finsetSum _ fun e _ =>
      (baseDensity_continuous γ F H₀ S t e).const_smul (spaceRate F.P e t)
  · exact continuous_finsetSum _ fun l _ => (F.a.label_spec ht l).1.smul continuous_const

theorem paired_continuous_time_field (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hb : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hp : Shapes F.a F.d F.k y φ (meshWidth 0 N))
    (hr : MeshGenerators γ F H₀ S) (ht : t ∈ Ioo 0 H)
    (hm : MassFlow F t) (hv : CenterFlow F t) :
    Continuous (matrixTime (runR F) t) := by
  obtain ⟨hΦ,hD⟩ := paired_field_continuous (γ := γ) (F := F) hp (Ioo_subset_Icc_self ht) H₀ S
  exact (hD.sub hΦ).congr fun x =>
    (eq_sub_of_add_eq (paired_field_evolution hg hc hb hp hr ht hm hv x).2.2).symm


theorem paired_run_increment {K : ℝ≥0} (hg : 1 < γ) (hH : 0 ≤ H) (hc : IsCutProfile H₀)
    (hb : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hp : Shapes F.a F.d F.k y φ (meshWidth 0 N))
    (hr : MeshGenerators γ F H₀ S)
    (ha : F.a.SmoothLabels) (hd : F.d.SmoothLabels) (hk : F.k.SmoothLabels)
    (hl : ∀ x, LipschitzOnWith K (fun s => trialZ γ F.U s x) (Icc 0 H))
    (hf : ∀ᵐ t ∂dx H, MassFlow F t) (hv : ∀ᵐ t ∂dx H, CenterFlow F t)
    (hm : ∀ t ∈ Icc 0 H, ∀ x, let Z := trialZ γ F.U t x
          Z * gasBracket (runR F t x) (runPhi F t x) * Z⁻¹ = -runMixSum γ F t x) :
    let E := compatError (trialZ γ F.U) (runPhi F)
    ∀ᵐ t ∂dx H, ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1,
      E t x - E t y = ∫ z in y..x, runSource γ F H₀ S t z := by
  intro E
  obtain ⟨L,hL⟩ := field_lipschitz hg hc hb hr ha hd hk
  have hi := compat_increment (Z := trialZ γ F.U) (R := runR F) (Φ := runPhi F) hH
    hb.spatial (fun _ _ _ => gasMatrix_isUnit _ _ _ _)
    (fun _ ht => slice_continuous F.a F.d F.k F.R ht) hl hL
  unfold dx at hi hf hv ⊢
  filter_upwards [hi,hf,hv,ae_restrict_mem measurableSet_Ioo] with t hinc hmt hvt ht
  have ht' := Ioo_subset_Icc_self ht
  have he := paired_field_evolution hg hc hb hp hr ht hmt hvt
  have hct := paired_continuous_time_field hg hc hb hp hr ht hmt hvt
  have hsp := (paired_field_continuous (γ := γ) (F := F) hp ht' H₀ S).1
  have eq : compatSource (trialZ γ F.U) (runR F) (runPhi F) t = runSource γ F H₀ S t :=
    funext fun z => source_identity z (he z).2.2 (hm t ht' z)
  rw [← eq]
  exact hinc (fun z => (he z).1) hct (fun z => (he z).2.1) hsp


omit [Fintype ν] in
theorem paired_ordinary_window (hg : MeshGaps F H₀ S)
    (hp : Shapes F.a F.d F.k y φ (meshWidth 0 N))
    (hc : OrdinaryWindow F S C V) (ht : t ∈ Icc 0 H)
    {i : κ} (hi : i ∉ S) (hq : F.d.labelDensity t x i ≠ 0) :
    let w := meshWidth 0 N
    uIoc (F.d.X i t) x ⊆ Ioc (x-w) (x+w) ∧
    (∫ z in uIoc (F.d.X i t) x, bandDensity F.d.X F.d.m F.d.φ t z) ≤ C * √w * V^2 := by
  intro w
  have hw : 0 < w := hp.small.1
  have hs : w^5 ≤ w*(1/16)^4 := by
    rw [show w^5 = w*w^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hp.small.2 4) hw.le
  have hd (j : κ) (z : ℝ) (h : F.d.labelDensity t z j ≠ 0) :
      |z-F.d.X j t| < w^5 := by
    by_contra! h'
    apply h
    rw [TrialBand.labelDensity,(hp.right j).2,leafShape_zero hp.kernel (pow_pos hw 5) h',mul_zero]
  obtain ⟨hl,hr⟩ := abs_lt.mp (hd i x hq)
  have hmi := lt_of_le_of_ne (F.d.pos i t ht) (Ne.symm (left_ne_zero_of_mul hq))
  let a := x-2*w^5
  have hpos : 0 < w^5 := pow_pos hw _
  have hu : uIoc (F.d.X i t) x ⊆ Icc a (a+4*w^5) := by
    apply uIoc_subset_uIcc.trans
    apply Icc_subset_Icc
    · exact le_min (by unfold a; linarith) (by unfold a; linarith)
    · exact max_le (by unfold a; linarith) (by unfold a; linarith)
  refine ⟨Ioc_subset_Ioc (le_min (by linarith) (by linarith))
    (max_le (by linarith) (by linarith)),?_⟩
  refine (setIntegral_mono_set (F.d.density_total ht).1.integrableOn
    (Eventually.of_forall (F.d.density_nonneg t ht)) hu.eventuallySubset).trans ?_
  refine le_trans (le_of_eq ?_) (hc t ht a)
  apply setIntegral_congr_fun measurableSet_Icc
  intro z hz
  symm
  apply Finset.sum_subset (Finset.subset_univ Sᶜ)
  intro j _ hj
  have hj' : j ∈ S := by simpa using hj
  by_contra h
  obtain ⟨hl',hr'⟩ := abs_lt.mp (hd j z h)
  have hnear : |F.d.X i t - (F.d.X j t - w^5)| ≤ 5*w^5 := by
    unfold a at hz
    rw [abs_le]
    constructor <;> linarith only [hl,hr,hl',hr',hz.1,hz.2,hpos]
  have hfar : (w-w^5)/2 ≤ _ := hg.launch t ht i hi hmi j hj'
  linarith only [hw,hs,hnear,hfar]

theorem paired_ordinary_motion_bound (hg : MeshGaps F H₀ S)
    (hp : Shapes F.a F.d F.k y φ (meshWidth 0 N))
    (hc : OrdinaryWindow F S C V)
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (ht : t ∈ Icc 0 H) (hB : 0 ≤ B) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hz : ∀ z, ‖trialZ γ F.U t z‖ ≤ B) (hr : ∀ e, ‖F.R t e‖ ≤ K) (x : ℝ) :
    let w := meshWidth 0 N
    let Q := bandDensity F.d.X F.d.m F.d.φ t x
    ordinaryDisplacement γ F S t x ≤ B*K *
      (Q*tubeMass F.a w t x + Q*tubeMass F.k w t x + Q*(C*√w*V^2)) := by
  intro w Q
  let D := tubeMass F.a w t x + tubeMass F.k w t x + C*√w*V^2
  have hd : 0 ≤ D := add_nonneg (add_nonneg
    (integral_nonneg (F.a.density_nonneg t ht))
    (integral_nonneg (F.k.density_nonneg t ht))) (by positivity)
  have hsum (z : ℝ) : (∑ e, bandsQ F.a F.d F.k t e z) =
      bandDensity F.a.X F.a.m F.a.φ t z + bandDensity F.d.X F.d.m F.d.φ t z +
      bandDensity F.k.X F.k.m F.k.φ t z := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    rfl
  calc
    _ ≤ ∑ i ∈ Sᶜ, F.d.labelDensity t x i * (B*K*D) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hq : F.d.labelDensity t x i = 0
      · simp [hq]
      apply mul_le_mul_of_nonneg_left _ (F.d.density_pos ht x i)
      have hx := spatial_comparison_center (a:=F.d.X i t) (x:=x) (Z:=trialZ γ F.U t)
        (bandsQ F.a F.d F.k t) (F.R t) (fun e => (bandsQ_spec F.a F.d F.k ht e).1)
        (fun e => (bandsQ_spec F.a F.d F.k ht e).2.1) hr (hm.spatial t ht) (fun z _ => hz z)
      apply hx.trans
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB hK)
      obtain ⟨hu,hδ⟩ := paired_ordinary_window hg hp hc ht (Finset.mem_compl.mp hi) hq
      have ha := (F.a.density_total ht).1
      have hi' := (F.d.density_total ht).1
      have hk := (F.k.density_total ht).1
      simp_rw [hsum]
      rw [integral_add (f := fun y => bandDensity F.a.X F.a.m F.a.φ t y +
        bandDensity F.d.X F.d.m F.d.φ t y) (ha.add hi').integrableOn hk.integrableOn,
        integral_add ha.integrableOn hi'.integrableOn]
      unfold D tubeMass
      rw [add_right_comm]
      exact add_le_add (add_le_add
        (setIntegral_mono_set ha.integrableOn (Eventually.of_forall
          (F.a.density_nonneg t ht)) hu.eventuallySubset)
        (setIntegral_mono_set hk.integrableOn (Eventually.of_forall
          (F.k.density_nonneg t ht)) hu.eventuallySubset)) hδ
    _ ≤ ∑ i, F.d.labelDensity t x i * (B*K*D) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => mul_nonneg (F.d.density_pos ht x i) (by positivity))
    _ = _ := by
      rw [← Finset.sum_mul]
      change Q * (B*K*D) = _
      unfold D
      ring


theorem paired_ordinary_tube_bound (hH : 0 ≤ H) (hg : MeshGaps F H₀ S)
    (hp : Shapes F.a F.d F.k y φ (meshWidth 0 N))
    (hc : OrdinaryWindow F S C V) (ho : F.Observables γ)
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hs : TrialBand.BandBounds F.a F.d F.k V)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hz : ∀ t ∈ Icc 0 H, ∀ z, ‖trialZ γ F.U t z‖ ≤ B)
    (hr : ∀ t ∈ Icc 0 H, ∀ e, ‖F.R t e‖ ≤ K) :
    let w := meshWidth 0 N
    Integrable (uncurry (ordinaryDisplacement γ F S)) ((volume.restrict (Icc 0 H)).prod volume) ∧
    (∫ t in (0:ℝ)..H, ∫ x, ordinaryDisplacement γ F S t x) ≤
      B*K*(32*w*V^2 + 2*H*C*√w*V^3) := by
  intro w
  let μ := (volume.restrict (Icc (0:ℝ) H)).prod (volume : Measure ℝ)
  let Q := fun z : ℝ × ℝ => bandDensity F.d.X F.d.m F.d.φ z.1 z.2
  let A := fun z : ℝ × ℝ => Q z * tubeMass F.a w z.1 z.2
  let D := fun z : ℝ × ℝ => Q z * tubeMass F.k w z.1 z.2
  let T := C*√w*V^2
  have hT : 0 ≤ T := by unfold T; positivity
  have hq : Integrable Q μ := by
    simpa only [mul_one,Q,μ] using F.d.band_mul_integrable (Q := fun _ => 1) continuousOn_const
  have hq' : (∫ z, Q z ∂μ) ≤ H*(2*V) := by
    rw [integral_prod _ hq]
    refine (integral_mono_ae hq.integral_prod_left (integrable_const (2*V)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (F.d.density_total ht).2.trans hs.td
    · rw [setIntegral_const,Real.volume_real_Icc_of_le hH,smul_eq_mul,sub_zero]
  obtain ⟨ha,ha'⟩ := F.d.weighted_tube_interval F.a (by intro he; cases he) hH hp.small.1.le hs.td hs.ta
  obtain ⟨hd,hd'⟩ := F.d.weighted_tube_interval F.k (by intro he; cases he) hH hp.small.1.le hs.td hs.tk
  change Integrable A μ at ha
  change Integrable D μ at hd
  rw [intervalIntegral.integral_of_le hH,← integral_Icc_eq_integral_Ioc] at ha' hd'
  have hlu : (∫ z, A z ∂μ) ≤ 16*w*V^2 := by rw [integral_prod _ ha]; exact ha'
  have hru : (∫ z, D z ∂μ) ≤ 16*w*V^2 := by rw [integral_prod _ hd]; exact hd'
  let W := fun z => B*K*(A z + D z + Q z*T)
  have hi : Integrable W μ := ((ha.add hd).add (hq.mul_const T)).const_mul _
  have hle : ∀ᵐ z ∂μ, 0 ≤ uncurry (ordinaryDisplacement γ F S) z ∧
      uncurry (ordinaryDisplacement γ F S) z ≤ W z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := H)))] with z ht
    change z.1 ∈ Icc 0 H at ht
    exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (F.d.density_pos ht z.2 i) (norm_nonneg _),
      paired_ordinary_motion_bound hg hp hc hm ht hB hK hC (hz _ ht) (hr _ ht) z.2⟩
  have hu := hi.mono' (ordinaryDisplacement_measurable ho S).aestronglyMeasurable
    (hle.mono fun z h => (Real.norm_of_nonneg h.1).trans_le h.2)
  refine ⟨hu,?_⟩
  rw [intervalIntegral.integral_of_le hH,← integral_Icc_eq_integral_Ioc]
  have hu' := integral_mono_ae hu hi (hle.mono fun _ h => h.2)
  rw [integral_prod _ hu] at hu'
  apply hu'.trans
  unfold W
  rw [integral_const_mul,integral_add (f := fun z => A z + D z) (ha.add hd) (hq.mul_const T),
    integral_add ha hd,integral_mul_const]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hlu hru) (mul_le_mul_of_nonneg_right hq' hT))
    (mul_nonneg hB hK)).trans_eq (by unfold T; ring)


end Evolution

end Weighted

end Glass.Reverse12
#print axioms Glass.Reverse12.JointBook.JointRules.column
#print axioms Glass.Reverse12.JointBook.JointRules.costCell

#print axioms Glass.Reverse12.Weighted.PhysicalRows.residual
#print axioms Glass.Reverse12.Weighted.PhysicalRows.support
#print axioms Glass.Reverse12.Weighted.Spend.total
#print axioms Glass.Reverse12.Weighted.Spend.rate_integral
#print axioms Glass.Reverse12.Weighted.paired_step
#print axioms Glass.Reverse12.JointBook.register_rate
#print axioms Glass.Reverse12.Weighted.paired_run_increment
#print axioms Glass.Reverse12.Weighted.paired_ordinary_tube_bound

