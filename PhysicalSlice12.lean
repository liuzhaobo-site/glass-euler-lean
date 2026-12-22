import MarkRows12
import StateIndex12
import MainPath12
import Next.TailReconstruction
import Paper.Sections.Inverse

/-! §5. The one-sided estimate on a physical row. We use the right
trace to evaluate sound speed and exclude finitely many endpoints
from the spatial average. The full transverse load is local in space. -/
noncomputable section
open Finset Real MeasureTheory Filter
open scoped Topology NNReal
namespace Glass.Walk12.Chain
open New12 Initial12 Evolution12 Interaction12 Refine12 Respeed12 StartRow12 Forward12

variable {γ δ D ε C X t y ρ : ℝ} {K : Set Point} {a : SlabData}

def sliceRate (γ : ℝ) := 5/8*(1-alpha γ)
def riseAt (γ : ℝ) (a : SlabData) (i : Fin a.m) :=
  sound γ (a.p (i.val+1)) - sound γ (a.p i.val)

def rowSound (γ : ℝ) (a : SlabData) (t y : ℝ) := sound γ (a.p (index a t y))

def localCost (D : ℝ) (a : SlabData) (t p ρ : ℝ) :=
  2*(D+1)*signedMass a t 0 (fun z => |z-p| ≤ ρ)

theorem sliceRate_pos (hg : 1 < γ) : 0 < sliceRate γ :=
  mul_pos (by norm_num) (by linarith [(alpha_bounds hg).2])

private theorem sound_log (hg : 1 < γ) (p : Point) :
    log (sound γ p) = log (√γ) + (1-alpha γ)*p.1 - beta γ*p.2.2 := by
  rw [sound,acousticC,cOut,zero_add,log_mul (sqrt_pos.mpr (zero_lt_one.trans hg)).ne'
    (exp_pos _).ne',log_exp,beta,one_div,inv_mul_eq_div]
  ring

private theorem sound_band (H : Box γ D ε K) (h : RowOK γ δ K a) (h₀ : a.p 0 = base γ)
    (hm : (D+1)*mass a ≤ D*ε) (j : ℕ) (hj : j ≤ a.m) :
    sound γ (a.p j) ∈ Set.Icc (3/4:ℝ) (5/4) := by
  have hv := H.band _ (all_near H h h₀ hm j hj) 0 (by rw [abs_zero]; exact H.small.le)
  rw [chi_zero,mul_one,abs_le] at hv
  unfold sound
  constructor <;> linarith

private theorem fan_states (h : RowOK γ δ K a) (i : Fin a.m)
    (hi : orientation (a.f i) = 1) :
    (a.p (i.val+1)).1 = (a.p i.val).1 + size (a.f i) ∧
    (a.p (i.val+1)).2.2 = (a.p i.val).2.2 := by
  have ha := (h i).1
  cases he : a.f i with
  | auxiliary e => simp [he,orientation,family] at hi
  | wave p j d =>
    rw [he] at ha hi
    have hj : j = 2 := by fin_cases j <;> simp [orientation,family] at hi ⊢
    subst j
    have hd : 0 ≤ d := by
      by_contra! hn
      norm_num [orientation,family,shock,hn.not_ge] at hi
    simp [ha.2.1,spaceWave,size,SliceFront.physicalMass,SliceFront.extra,
      abs_of_nonneg hd,max_eq_right (neg_nonpos.mpr hd)]

private theorem step_size (H : Box γ D ε K) (h : RowOK γ δ K a) (i : Fin a.m) :
    ‖a.p (i.val+1)-a.p i.val‖ ≤ (D+1)*size (a.f i) := by
  have hD := H.lip.1
  have ha := (h i).1
  cases he : a.f i with
  | auxiliary e =>
    rw [he] at ha
    rw [ha.2.2.1,size,SliceFront.physicalMass,SliceFront.extra,zero_add]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  | wave p k d =>
    rw [he] at ha
    rw [ha.2.1,size,SliceFront.physicalMass,SliceFront.extra,add_zero]
    exact (H.lip.2 k _ ha.2.2.1 d ha.2.2.2.2.1).trans
      (mul_le_mul_of_nonneg_right (lt_add_one D).le (abs_nonneg d))

private theorem entropy_small (hg : 1 < γ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    beta γ * jump γ s ≤ (1-alpha γ)*s/6 := by
  obtain ⟨ha,hb⟩ := alpha_bounds hg
  have hc := beta_pos hg
  have hd : beta γ ≤ 1/2 := by linarith [alpha_add_beta hg]
  have hz : 2*beta γ*alpha γ*s^2 ≤ 1/6 := calc
    _ ≤ 2*(1/2:ℝ)*(1/2)*(1/2)^2 := by gcongr
    _ ≤ _ := by norm_num
  have hu := (le_abs_self _).trans (small_jump hg hs hs')
  unfold shockCoeff at hu
  linarith only [mul_le_mul_of_nonneg_right hz (mul_nonneg
    (show 0 ≤ 1-alpha γ by linarith) hs),mul_le_mul_of_nonneg_left hu hc.le]

theorem physical_step (H : Box γ D ε K) (h : RowOK γ δ K a) (h₀ : a.p 0 = base γ)
    (hm : (D+1)*mass a ≤ D*ε) (hs : mass a ≤ 1/2) (i : Fin a.m) :
    (orientation (a.f i) = -1 → riseAt γ a i ≤ -(sliceRate γ)*size (a.f i)) ∧
    (orientation (a.f i) = 1 → riseAt γ a i ≤ 2*sliceRate γ*size (a.f i)) ∧
    riseAt γ a i ≤ 2*(D+1)*size (a.f i) := by
  have hg := H.gas
  obtain ⟨ha,hb⟩ := alpha_bounds hg
  have hc := beta_pos hg
  have hd : 0 ≤ 1-alpha γ := by linarith
  have hn := (h i).2.2.2.le
  have hR := sound_band H h h₀ hm (i.val+1) i.isLt
  have hL := sound_band H h h₀ hm i.val i.isLt.le
  have hp : 0 < sound γ (a.p (i.val+1)) := by linarith only [hR.1]
  have hq : 0 < sound γ (a.p i.val) := by linarith only [hL.1]
  have hu : riseAt γ a i ≤ sound γ (a.p (i.val+1)) *
      ((1-alpha γ)*((a.p (i.val+1)).1 - (a.p i.val).1) +
        beta γ*((a.p i.val).2.2 - (a.p (i.val+1)).2.2)) := by
    have he := log_le_sub_one_of_pos (div_pos hq hp)
    rw [log_div hq.ne' hp.ne',sound_log hg,sound_log hg] at he
    rw [le_sub_iff_add_le] at he
    unfold riseAt
    linarith only [(le_div_iff₀ hp).mp he]
  refine ⟨?_,?_,?_⟩
  · intro hi
    have hs' : size (a.f i) ≤ 1/2 :=
      (single_le_sum (f := fun j => size (a.f j)) (fun j _ => (h j).2.2.2.le) (mem_univ i)).trans hs
    rw [(jump_data h i hi).2.1,shock_entropy h i hi] at hu
    unfold sliceRate
    linarith only [hu,mul_le_mul_of_nonneg_left (entropy_small hg hn hs') hp.le,
      mul_le_mul_of_nonneg_right hR.1 (mul_nonneg hd hn)]
  · intro hi
    obtain ⟨hf,he⟩ := fan_states h i hi
    rw [hf,he] at hu
    unfold sliceRate
    linarith only [hu,mul_le_mul_of_nonneg_right hR.2 (mul_nonneg hd hn)]
  have hD := H.lip.1
  have hw := step_size H h i
  have h₁ : (a.p (i.val+1)).1 - (a.p i.val).1 ≤ (D+1)*size (a.f i) :=
    (le_abs_self _).trans ((norm_fst_le (a.p (i.val+1)-a.p i.val)).trans hw)
  have h₂ : (a.p i.val).2.2 - (a.p (i.val+1)).2.2 ≤ (D+1)*size (a.f i) := by
    rw [norm_sub_rev] at hw
    exact (le_abs_self _).trans ((norm_snd_le _).trans ((norm_snd_le _).trans hw))
  have h₃ := add_le_add (mul_le_mul_of_nonneg_left h₁ hd) (mul_le_mul_of_nonneg_left h₂ hc.le)
  rw [← add_mul] at h₃
  have h₄ : 1-alpha γ+beta γ ≤ 3/2 := by linarith [alpha_add_beta hg]
  have h₅ := h₃.trans (mul_le_mul_of_nonneg_right h₄ (mul_nonneg (by positivity) hn))
  linarith only [hu,mul_le_mul_of_nonneg_left h₅ hp.le,
    mul_le_mul_of_nonneg_right hR.2 (mul_nonneg (show 0 ≤ D+1 by positivity) hn),
    mul_nonneg (show 0 ≤ D+1 by positivity) hn]

theorem strict_flight {u v : ℝ} (ht : t ∈ Set.Ioo u v)
    (hu : Monotone (slabPos a u)) (hv : Monotone (slabPos a v))
    (hb : Binary a v) : StrictMono (slabPos a t) := by
  intro i j hij
  rcases lt_trichotomy (a.s i) (a.s j) with he|he|he
  · have hs := hu hij.le
    unfold slabPos at hs ⊢
    linarith only [hs,mul_pos (sub_pos.mpr he) (sub_pos.mpr ht.1)]
  · have hs := hv hij.le
    have hne : slabPos a v i ≠ slabPos a v j := by
      intro h
      exact (hb _ ⟨i,j,hij,h,rfl,he.symm.le⟩ i j hij h rfl).2.2.ne he.symm
    have hh := lt_of_le_of_ne hs hne
    unfold slabPos at hh ⊢
    rw [he] at hh ⊢
    linarith only [hh]
  have hs := hv hij.le
  unfold slabPos at hs ⊢
  linarith only [hs,mul_pos (sub_pos.mpr he) (sub_pos.mpr ht.2)]

private theorem sum_rise (H : Box γ D ε K) (h : RowOK γ δ K a) (h₀ : a.p 0 = base γ)
    (hm : (D+1)*mass a ≤ D*ε) (hs : mass a ≤ 1/2)
    (Q : ℝ → Prop) [DecidablePred Q] :
    (∑ i with Q (slabPos a t i), riseAt γ a i) ≤
    2*(D+1)*signedMass a t 0 Q + 2*sliceRate γ*signedMass a t 1 Q -
      sliceRate γ*signedMass a t (-1) Q/4 := by
  simp only [signedMass,sum_filter,mul_sum,Finset.sum_div,← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  by_cases hQ : Q (slabPos a t i)
  · have hp := physical_step H h h₀ hm hs i
    have hor : orientation (a.f i) = -1 ∨ orientation (a.f i) = 1 ∨
        orientation (a.f i) = 0 := by unfold orientation; split_ifs <;> simp
    rcases hor with he|he|he
    · norm_num [hQ,he]
      linarith only [hp.1 he,mul_nonneg (sliceRate_pos H.gas).le (h i).2.2.2.le]
    · norm_num [hQ,he]
      exact hp.2.1 he
    · simpa [hQ,he] using hp.2.2
  simp [hQ]

private theorem segment {p : ℝ} (hl : p < y) (ho : Monotone (slabPos a t)) :
    (∑ i with p < slabPos a t i ∧ slabPos a t i ≤ y, riseAt γ a i) =
      rowSound γ a t y - rowSound γ a t p := by
  have hu (z : ℝ) : leftTailSum (slabPos a t) (riseAt γ a) z =
      rowSound γ a t z - sound γ (a.p 0) :=
    tail_reconstruction _ (fun i => sound γ (a.p i)) ho z
  rw [← sub_sub_sub_cancel_right (rowSound γ a t y) (rowSound γ a t p) (sound γ (a.p 0)),
    ← hu y,← hu p,leftTailSum,leftTailSum,← sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro i _
  rcases le_or_gt (slabPos a t i) p with h|h
  · simp [h,h.not_gt,h.trans hl.le]
  simp [h,h.not_ge]

private theorem separate {j : Fin a.m} (P Q : ℝ → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ i, P (slabPos a t i) ↔ i = j ∨ Q (slabPos a t i))
    (hQ : ¬ Q (slabPos a t j)) (f : Fin a.m → ℝ) :
    (∑ i with P (slabPos a t i), f i) = f j + ∑ i with Q (slabPos a t i), f i := by
  have he : univ.filter (fun i => P (slabPos a t i)) =
      insert j (univ.filter (fun i => Q (slabPos a t i))) := by
    ext i
    simp [hP]
  rw [he,sum_insert (by simp [hQ])]

private theorem charge (H : Box γ D ε K) (h : RowOK γ δ K a) (h₀ : a.p 0 = base γ)
    (hm : (D+1)*mass a ≤ D*ε) (hs : mass a ≤ 1/2)
    (j : Fin a.m) (hj : orientation (a.f j) = -1)
    (P Q : ℝ → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ i, P (slabPos a t i) ↔ i = j ∨ Q (slabPos a t i))
    (hQ : ¬ Q (slabPos a t j)) (hr : ∀ z, Q z → |z - slabPos a t j| ≤ ρ)
    {E : ℝ} (hE : E ≤ -sliceRate γ * size (a.f j)/4) :
    (∑ i with Q (slabPos a t i), riseAt γ a i) + E ≤
      localCost D a t (slabPos a t j) ρ +
      2*sliceRate γ*signedMass a t 1 Q - sliceRate γ*signedMass a t (-1) P/4 := by
  have he : signedMass a t (-1) P = size (a.f j)+signedMass a t (-1) Q := by
    simpa [signedMass,← sum_filter,hj,filter_filter,and_comm] using
      separate P Q hP hQ (fun i => if orientation (a.f i) = -1 then size (a.f i) else 0)
  have hD := H.lip.1
  have ht : 2*(D+1)*signedMass a t 0 Q ≤ localCost D a t (slabPos a t j) ρ := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (h i).2.2.2.le)
    intro i hi
    obtain ⟨hu,ho,hq⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hu,ho,hr _ hq⟩
  rw [he]
  linarith only [ht,hE,sum_rise (t := t) H h h₀ hm hs Q]

theorem physical_slice (H : Box γ D ε K) (h : RowOK γ δ K a) (h₀ : a.p 0 = base γ)
    (hm : (D+1)*mass a ≤ D*ε) (hs : mass a ≤ 1/2)
    (hsharp : Gap12.Sharp γ a) (ho : StrictMono (slabPos a t))
    (j : Fin a.m) (hj : orientation (a.f j) = -1)
    (hy : y ∉ Set.range (slabPos a t)) (hr : |y - slabPos a t j| ≤ ρ) :
    Base.PhysicalSlice a t (slabPos a t j) (rowSound γ a t) (a.s j)
      (sliceRate γ) (localCost D a t (slabPos a t j) ρ) y := by
  have hk : shock (a.f j) = some true := by
    unfold orientation at hj
    split_ifs at hj <;> first | assumption | norm_num at hj
  have hv := hsharp j true hk
  simp [Gap12.sign] at hv
  have hd := (physical_step H h h₀ hm hs j).1 hj
  unfold riseAt at hd
  have ha := le_abs_self (sound γ (a.p j.val) - sound γ (a.p (j.val+1)))
  have hp : rowSound γ a t (slabPos a t j) = sound γ (a.p (j.val+1)) := by
    have he : univ.filter (fun i => slabPos a t i ≤ slabPos a t j) = Iic j := by
      ext i
      simp [ho.le_iff_le]
    rw [rowSound,index,he,Fin.card_Iic]
  constructor
  · intro hl
    have he : sound γ (a.p (j.val+1)) - a.s j ≤ -sliceRate γ * size (a.f j)/4 :=
      by linarith only [hd,ha,hv.1]
    have hu := charge (t := t) (ρ := ρ) H h h₀ hm hs j hj
      (fun z => slabPos a t j ≤ z ∧ z ≤ y) (fun z => slabPos a t j < z ∧ z ≤ y)
      (by intro i; rw [← ho.injective.eq_iff]; constructor
          · rintro ⟨hh,hi⟩; exact hh.eq_or_lt.imp Eq.symm (fun e => ⟨e,hi⟩)
          · rintro (hh|hh); exact ⟨hh.ge,hh.trans_le hl.le⟩; exact ⟨hh.1.le,hh.2⟩)
      (fun e => lt_irrefl _ e.1) (fun z hz => by
        rw [abs_of_pos (sub_pos.mpr hz.1)]
        exact (sub_le_sub_right hz.2 _).trans ((le_abs_self _).trans hr)) he
    rw [segment hl ho.monotone,hp] at hu
    linarith only [hu]
  intro hl
  have he : a.s j - sound γ (a.p j.val) ≤ -sliceRate γ * size (a.f j)/4 :=
    by linarith only [hd,ha,hv.2]
  let P := fun z => y ≤ z ∧ z ≤ slabPos a t j
  let Q := fun z => y ≤ z ∧ z < slabPos a t j
  have hP (i) : P (slabPos a t i) ↔ i = j ∨ Q (slabPos a t i) := by
    rw [← ho.injective.eq_iff]
    constructor
    · rintro ⟨hi,hh⟩; exact hh.eq_or_lt.imp id (fun e => ⟨hi,e⟩)
    · rintro (hh|hh); exact ⟨hl.le.trans_eq hh.symm,hh.le⟩; exact ⟨hh.1,hh.2.le⟩
  have hQ : ¬ Q (slabPos a t j) := fun h' => lt_irrefl _ h'.2
  have hu := charge (t := t) (ρ := ρ) H h h₀ hm hs j hj P Q hP hQ (fun z hz => by
    rw [abs_of_neg (sub_neg.mpr hz.2)]
    linarith only [hz.1,(abs_le.mp hr).1]) he
  have hseg := segment (γ := γ) hl ho.monotone
  have heq : (univ.filter fun i => y < slabPos a t i ∧ slabPos a t i ≤ slabPos a t j) =
      univ.filter fun i => P (slabPos a t i) := by
    ext i
    have hne : y ≠ slabPos a t i := fun e => hy ⟨i,e.symm⟩
    simp [P,lt_iff_le_and_ne,hne]
  rw [heq,separate P Q hP hQ,hp] at hseg
  unfold riseAt at hseg hu
  linarith only [hseg,hu]

theorem rowSound_integrable (ho : Monotone (slabPos a t)) (u v : ℝ) :
    IntervalIntegrable (rowSound γ a t) volume u v := by
  rw [intervalIntegrable_iff]
  let μ : Measure ℝ := volume.restrict (Set.uIoc u v)
  have : IsFiniteMeasure μ := ⟨by simp [μ,Set.uIoc]⟩
  let f (i : Fin a.m) (y : ℝ) := if slabPos a t i ≤ y then riseAt γ a i else 0
  have hi (i) (_ : i ∈ univ) : Integrable (f i) μ :=
    (integrable_const _).indicator (measurableSet_Ici (a := slabPos a t i))
  refine ((integrable_finsetSum _ hi).add (integrable_const (sound γ (a.p 0)))).congr ?_
  refine Eventually.of_forall fun z => ?_
  exact sub_eq_iff_eq_add.mp
    (tail_reconstruction (slabPos a t) (fun i => sound γ (a.p i)) ho z).symm |>.symm

namespace Base
open scoped Classical
variable {B m n : ℕ} {x : Chain} {h : x.Base γ δ ε C X K B}

/-- A one-sided strip bound suffices to exclude the initial return fan. -/
theorem strip_slice (hn : n ≤ x.n) (s : Obs x n) (i : ↥(h.survivors n))
    {c : ℝ → ℝ} {v L R : ℝ} (hL : 0 ≤ L) (hy : 1/2+5/4*s.t < y)
    (hp : PhysicalSlice (x.b s.k) s.t (h.shockAt n s i) c v L R y) :
    Slice (h.leftOver n) h.fanCharge (h.shockAt n) (h.fanAt n) (h.liveFans n) i s c v L R y := by
  constructor
  · intro hx
    exact (to_slice hn s i hL (by linarith only [hx]) hp).1 hx
  intro hx
  have h₁ := h.physical_fans hn s (fun z => y ≤ z ∧ z < h.shockAt n s i)
    (fun z hz => hy.trans_le hz.1)
  have h₂ := h.physical_shocks hn s (fun z => y ≤ z ∧ z ≤ h.shockAt n s i)
  exact (hp.2 hx).trans (sub_le_sub
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by positivity)))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hL) (by norm_num)))

end Base

namespace Complete
open scoped Classical
variable {B m n : ℕ} {x : Chain} (p : x.Complete γ δ ε C X K B m a)
variable {Z Y : ℝ → ℝ} {ν u e : ℝ}

theorem marked_derivative (H : Box γ D ε K)
    (hm : (D+1)*(2*mass a) ≤ D*ε) (hs : 2*mass a ≤ 1/2)
    (hn : n ≤ x.n) (s : Obs x n) (ht : s.t ∈ Set.Ioo (x.t s.k) (x.t (s.k+1)))
    (M : p.walk.Marks n) (i : ↥(p.walk.survivors n)) (hi : i ∉ M.bad)
    (hp : Z s.t = p.walk.shockAt n s i)
    (hx : HasDerivAt Z (p.walk.velocity (p.walk.key i.val) s.k) s.t)
    (hy : HasDerivAt Y u s.t) (hν : 0 < ν) (hstrip : 1/2+5/4*s.t < Y s.t - ν)
    (ha : |u - (∫ y in (Y s.t - ν)..Y s.t, rowSound γ (x.b s.k) s.t y)/ν| ≤ e)
    (hg : ν < |Y s.t - Z s.t|) :
    deriv (fun r => |Y r-Z r|) s.t ≤ e +
      localCost D (x.b s.k) s.t (Z s.t) (|Y s.t-Z s.t|+ν) := by
  have hk := s.index.trans hn
  have hr := p.walk.rows s.k hk
  have ho := strict_flight ht hr.faces.1 hr.faces.2 hr.binary
  have hsharp := (p.guards s.k hk).2 (ht.1.trans ht.2)
  have hstock : mass (x.b s.k) ≤ 2*mass a := by
    have hl : p.run.total = 2*mass a :=
      (congrArg (fun a : ℝ => 2*a) (p.walk.book.track p.walk.routing).cohort.stock).trans
        (congrArg (fun a : ℝ => 2*a) p.stock)
    exact (p.run.mass_bounds _ hk).1.trans_eq hl
  obtain ⟨j,hj,hd,_⟩ := p.walk.front _ s.k hk
    ((p.walk.key_data _).1.trans_le (Nat.zero_le _)) (p.walk.survivor_live n i s)
  have hj' := hd.symm.trans ((p.walk.launch i.val).2.1.trans (p.walk.survivor_data n i).1.1)
  have hz : p.walk.shockAt n s i = slabPos (x.b s.k) s.t j := by
    simp [Base.shockAt,Base.path,hj,FrontHistory.position,G]
  have hv : p.walk.velocity (p.walk.key i.val) s.k = (x.b s.k).s j := by
    simp [Base.velocity,hj,FrontHistory.velocity,G]
  have hL := (sliceRate_pos H.gas).le
  refine compare_average (M.good i hi).1 (M.good i hi).2 hν hL hp hx hy
    (rowSound_integrable ho.monotone _ _) ha ?_ hg
  have hzero : ∀ᵐ y : ℝ, y ∉ Set.range (slabPos (x.b s.k) s.t) :=
    ae_iff.mpr (by simpa [Set.range] using
      (Set.countable_range (slabPos (x.b s.k) s.t)).measure_zero volume)
  filter_upwards [ae_restrict_of_ae hzero,ae_restrict_mem measurableSet_Icc] with y hne hmem
  apply Base.strip_slice hn s i hL (hstrip.trans_le hmem.1)
  rw [hv,hz,hp,hz]
  have hD := H.lip.1
  apply physical_slice H hr.legal hr.tails.1
    ((mul_le_mul_of_nonneg_left hstock (by positivity)).trans hm)
    (hstock.trans hs) hsharp ho j hj' hne
  rw [← hz,← hp]
  have h₁ := le_abs_self (Y s.t-Z s.t)
  have h₂ := neg_le_abs (Y s.t-Z s.t)
  exact abs_le.mpr ⟨by linarith only [hmem.1,h₂],by linarith only [hmem.2,h₁,hν]⟩

end Complete

open Set

/-- The transverse estimate required from the finite label history on
a stopped time interval. Each weight is charged once, over all visits. -/
def Visits (x : Chain) (D ν T : ℝ) (Z Y : ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (z : ι → ℝ → ℝ) (V : ι → Set ℝ) (w : ι → ℝ),
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j) ≤ 1/16 ∧
    (∀ j, MeasurableSet (V j)) ∧ (∀ j, V j ⊆ Set.Icc 0 T) ∧
    (∀ j, ∀ t ∈ V j, |z j t| ≤ |Y t-Z t| + ν) ∧
    (∀ j, ∀ s ∈ V j, ∀ t ∈ V j, |s-t| ≤ 2 * |z j s-z j t|) ∧
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∀ k ≤ x.n, t ∈ Set.Ioo (x.t k) (x.t (k+1)) →
      localCost D (x.b k) t (Z t) (|Y t-Z t|+ν) ≤ load V w t

namespace Complete
open scoped Classical
variable {B m n : ℕ} {x : Chain} (p : x.Complete γ δ ε C X K B m a)
variable {Z Y M e : ℝ → ℝ} {ν T b N r d : ℝ} {L : ℝ≥0}

theorem trailer (hcut : ∀ k ≤ x.n, x.t k ≤ 2 → k ≤ n)
    (i : ↥(p.walk.survivors n)) :
    ∃ Z, p.walk.OnRow (p.walk.key i.val) Z ∧ Z 0 = slabPos (x.b 0) 0 i.val := by
  have h : p.walk.Alive (p.walk.key i.val) := ⟨(p.walk.key_data _).1,fun k hk ht =>
    (p.walk.survivor_data n i).2.trans_le (p.walk.labels.decreasing _ (hcut k hk ht))⟩
  obtain ⟨Z,hZ⟩ := h.interpolate p.endtime
  refine ⟨Z,hZ,?_⟩
  rw [hZ 0 (Nat.zero_le _) 0 ⟨le_rfl,by norm_num⟩
    ⟨p.walk.start.le,p.walk.start.symm.le.trans (p.walk.rows 0 (Nat.zero_le _)).time⟩]
  exact (p.walk.launch i.val).2.2

theorem trailer_speed (hcut : ∀ k ≤ x.n, x.t k ≤ 2 → k ≤ n)
    (i : ↥(p.walk.survivors n)) (hZ : p.walk.OnRow (p.walk.key i.val) Z) :
    Marker12.Speed 2 (3/4) (5/4) Z := by
  apply hZ.speed p.endtime
  intro k hk ht
  have hp := (p.walk.survivor_data n i).2.trans_le
    (p.walk.labels.decreasing _ (hcut k hk ht))
  obtain ⟨j,hj,hd,_⟩ := p.walk.front _ k hk
    ((p.walk.key_data _).1.trans_le (Nat.zero_le _)) hp
  have hj' := hd.symm.trans ((p.walk.launch i.val).2.1.trans (p.walk.survivor_data n i).1.1)
  have hv : p.walk.velocity (p.walk.key i.val) k = (x.b k).s j := by
    simp [Base.velocity,hj,FrontHistory.velocity,G]
  rw [hv]
  exact ((p.walk.rows k hk).legal j).2.2.1.2.2.1
    (jump_data (p.walk.rows k hk).legal j hj').1

theorem trailer_lip (hcut : ∀ k ≤ x.n, x.t k ≤ 2 → k ≤ n)
    (i : ↥(p.walk.survivors n)) (hZ : p.walk.OnRow (p.walk.key i.val) Z) :
    LipschitzOnWith 2 Z (Set.Icc 0 2) := by
  have hc := p.trailer_speed hcut i hZ
  have aux (s t) (hs : s ∈ Set.Icc (0:ℝ) 2) (ht : t ∈ Set.Icc (0:ℝ) 2) (hst : s ≤ t) :
      dist (Z t) (Z s) ≤ (↑(2:ℝ≥0) : ℝ)*dist t s := by
    obtain ⟨hl,hu⟩ := hc s hs t ht hst
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst),abs_le]
    norm_num
    constructor <;> linarith only [hl,hu,hst]
  refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
  rcases le_total s t with h|h
  · exact aux _ _ hs ht h
  rw [dist_comm,dist_comm t s]
  exact aux _ _ ht hs h

theorem marked_gap (H : Box γ D ε K)
    (hm : (D+1)*(2*mass a) ≤ D*ε) (hs : 2*mass a ≤ 1/2)
    (hn : n ≤ x.n) (hcut : ∀ k ≤ x.n, x.t k ≤ 2 → k ≤ n)
    (A : p.walk.Marks n) (i : ↥(p.walk.survivors n)) (hi : i ∉ A.bad)
    (hZ : p.walk.OnRow (p.walk.key i.val) Z) (hT : T ≤ 2)
    (hY : LipschitzOnWith L Y (Set.Icc 0 T))
    (hν : 0 < ν) (h0 : |Y 0-Z 0| ≤ ν)
    (he : IntegrableOn e (Set.Icc 0 T)) (hen : ∀ t ∈ Set.Icc 0 T, 0 ≤ e t)
    (hstrip : ∀ t ∈ Set.Icc 0 T, 1/2+5/4*t < Y t - ν)
    (ha : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∀ k ≤ x.n,
      t ∈ Set.Ioo (x.t k) (x.t (k+1)) →
      |deriv Y t - (∫ y in (Y t - ν)..Y t, rowSound γ (x.b k) t y)/ν| ≤ e t)
    (hv : x.Visits D ν T Z Y) :
    ∀ t ∈ Set.Icc 0 T, |Y t-Z t| ≤ 2*ν + 2 * ∫ u in Set.Icc 0 T, e u := by
  have hsub : Set.Icc 0 T ⊆ Set.Icc (0:ℝ) 2 := Set.Icc_subset_Icc_right hT
  have hL := (p.trailer_lip hcut i hZ).mono hsub
  have hf : LipschitzOnWith (L+2) (fun t => |Y t-Z t|) (Set.Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
    rw [Real.dist_eq]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans
      (by simpa only [Real.dist_eq,Pi.sub_apply] using (hY.sub hL).dist_le_mul t ht s hs)
  obtain ⟨ι,hι,z,V,w,hw,hb,hm',hv',hr,ht,hd⟩ := hv
  refine marker_gap hf h0 hν.le he hen z V w hw hb hm' hv' hr ht ?_
  have hdy : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), DifferentiableAt ℝ Y t := by
    by_cases ht' : 0 ≤ T
    · have hu := hY
      rw [← Set.uIcc_of_le ht'] at hu
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hu.absolutelyContinuousOnInterval.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t h ht''
      rw [Set.uIcc_of_le ht'] at h
      exact h ht''
    simp [Set.Icc_eq_empty_of_lt (lt_of_not_ge ht')]
  filter_upwards [ae_restrict_mem measurableSet_Icc,ha,hd,hdy,
    ae_restrict_of_ae_restrict_of_subset hsub (hZ.derivative p.endtime)] with t ht' he' hv'' hy hz
  intro hg
  obtain ⟨k,hk,hs',hx⟩ := hz
  have ht₂ := hsub ht'
  let s : Obs x n := ⟨k,t,hcut k hk (hs'.1.le.trans ht₂.2),Set.Ioo_subset_Icc_self hs',ht₂.2⟩
  have hp : Z s.t = p.walk.shockAt n s i := hZ k hk t ht₂ s.time
  exact (p.marked_derivative H hm hs hn s hs' A i hi hp hx hy.hasDerivAt hν
    (hstrip t ht') (he' k hk hs') hg).trans (add_le_add le_rfl (hv'' k hk hs'))

/-- The physical trailer stays on the left, including on event faces. -/
theorem before_main {j : Fin (x.b 0).m} (hM : p.MainPath j b r M)
    (hj : orientation ((x.b 0).f j) = -1)
    (hn : n ≤ x.n) (hcut : ∀ k ≤ x.n, x.t k ≤ 2 → k ≤ n)
    (i : ↥(p.walk.survivors n)) (hij : i.val ≤ j)
    (hZ : p.walk.OnRow (p.walk.key i.val) Z) :
    ∀ t ∈ Set.Icc (0:ℝ) 2, Z t ≤ M t := by
  intro t ht
  obtain ⟨k,hk,ht'⟩ := Base.cover_two p.endtime t ht p.walk.start
  let s : Obs x n := ⟨k,t,hcut k hk (ht'.1.trans ht.2),ht',ht.2⟩
  have hkind : p.walk.labels.kind (p.walk.key j) = 2 := by
    have hd := (p.walk.launch j).2.1.trans hj
    by_contra he
    norm_num [Transfers.dir,he] at hd
  have hi := p.walk.survivor_live n i s
  have hm := hM.alive.2 k hk (ht'.1.trans ht.2)
  rw [hZ k hk t ht ht',hM.through k hk t ht ht']
  exact p.walk.path_le hn s ((p.walk.key_data _).1.trans_le (Nat.zero_le _))
    (hM.alive.1.trans_le (Nat.zero_le _)) hi hm
    (p.walk.labels.ordered hk (p.walk.key_data _).1 hM.alive.1 hi hm
      ((p.walk.survivor_kind n i).trans hkind.symm)
      (by rw [(p.walk.key_data _).2,(p.walk.key_data _).2]; exact hij))

/-- Only strictly pre-contact rows of positive length need a lower
bound on the difference of the physical velocities. -/
theorem close_from_rows {j : Fin (x.b 0).m} (hM : p.MainPath j b r M)
    (i : ↥(p.walk.survivors n)) (hZ : p.walk.OnRow (p.walk.key i.val) Z)
    (hv : ∀ k ≤ x.n, x.t k < x.t (k+1) → x.t k < 2 → Z (x.t k) < M (x.t k) →
      d ≤ p.walk.velocity (p.walk.key i.val) k - p.walk.velocity (p.walk.key j) k) :
    ∀ t ∈ Set.Icc (0:ℝ) 2, (∀ r ∈ Set.Ico 0 t, Z r < M r) →
      ∀ s ∈ Set.Icc 0 t, d*(t-s) ≤ (M s-Z s) - (M t-Z t) := by
  intro t ht hpre s hs
  have hn (k) (hk : k ≤ x.n+1) : 0 ≤ x.t k := by
    induction k with
    | zero => exact p.walk.start.ge
    | succ k ih =>
      exact (ih (by omega)).trans (p.walk.rows k (by omega)).time
  have fly (k) (hk : k ≤ x.n) (u v : ℝ) (hl : x.t k ≤ u) (hu : u ≤ v)
      (hv' : v ≤ x.t (k+1)) (ht' : v ≤ t) :
      d*(v-u) ≤ (M u-Z u) - (M v-Z v) := by
    rcases hu.eq_or_lt with he|he
    · simp [he]
    have h0 := hn k (by omega)
    have h₁ := hl.trans_lt he
    have hd := hv k hk (h₁.trans_le hv') ((h₁.trans_le ht').trans_le ht.2)
      (hpre _ ⟨h0,h₁.trans_le ht'⟩)
    have h₂ : u ∈ Set.Icc (0:ℝ) 2 := ⟨h0.trans hl,he.le.trans (ht'.trans ht.2)⟩
    have h₃ : v ∈ Set.Icc (0:ℝ) 2 := ⟨h₂.1.trans he.le,ht'.trans ht.2⟩
    have eq {f : ℝ → ℝ} {q : p.walk.book.Key} (hf : p.walk.OnRow q f) :
        f v = f u + (v-u)*p.walk.velocity q k := by
      rw [hf k hk v h₃ ⟨h₁.le,hv'⟩,hf k hk u h₂ ⟨hl,he.le.trans hv'⟩]
      exact x.G.position_eq _ _ _ _
    linarith only [eq hZ,eq hM.through,mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr he.le)]
  have all (k) (hk : k ≤ x.n+1) (v : ℝ) (hl : s ≤ v) (hu : v ≤ t) (hv' : v ≤ x.t k) :
      d*(v-s) ≤ (M s-Z s) - (M v-Z v) := by
    induction k generalizing v with
    | zero =>
      rw [p.walk.start] at hv'
      simp [le_antisymm hl (hv'.trans hs.1)]
    | succ k ih =>
      rcases le_total v (x.t k) with h|h
      · exact ih (by omega) v hl hu h
      rcases le_total (x.t k) s with g|g
      · exact fly k (by omega) _ _ g hl hv' hu
      linarith only [ih (by omega) _ g (h.trans hu) le_rfl,fly k (by omega) _ _ le_rfl h hv' hu]
  exact all (x.n+1) le_rfl t hs.2 le_rfl (by rw [p.endtime]; linarith only [ht.2])

/-- Absorption near a prescribed meeting on a possibly different
limiting main trajectory. The marker derivative is compared at Y itself.
The correction M-F only enters the final stopped comparison. -/
theorem marked_absorption {F : ℝ → ℝ} {κ : ℝ} (H : Box γ D ε K)
    (hm : (D+1)*(2*mass a) ≤ D*ε) (hs : 2*mass a ≤ 1/2)
    (hn : n ≤ x.n) (hcut : ∀ k ≤ x.n, x.t k ≤ 2 → k ≤ n)
    (A : p.walk.Marks n) (i : ↥(p.walk.survivors n)) (hi : i ∉ A.bad)
    (hZ : p.walk.OnRow (p.walk.key i.val) Z)
    (hT : T ∈ Set.Icc (0:ℝ) (4/3)) (hY : LipschitzOnWith L Y (Set.Icc 0 T))
    (hν : 0 < ν) (hν' : ν ≤ 1/4) (h0 : |Y 0-Z 0| ≤ ν)
    (he : IntegrableOn e (Set.Icc 0 T)) (hen : ∀ t ∈ Set.Icc 0 T, 0 ≤ e t)
    (ha : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∀ k ≤ x.n,
      t ∈ Set.Ioo (x.t k) (x.t (k+1)) →
      |deriv Y t - (∫ y in (Y t - ν)..Y t, rowSound γ (x.b k) t y)/ν| ≤ e t)
    (hv : ∀ u ∈ Set.Icc 0 T, (∀ r ∈ Set.Ico 0 u, Z r < M r) → x.Visits D ν u Z Y)
    (hM : MainMotion γ b r M) (hF : Marker12.Speed 2 (3/4) (5/4) F)
    (hF₀ : 2 ≤ F 0) (hκ : ∀ t ∈ Set.Icc 0 T, |M t-F t| ≤ κ)
    (hle : ∀ t ∈ Set.Icc (0:ℝ) 2, Z t ≤ M t)
    (hmeet : Y T = F T) (hd : 0 < d) (hN : 2 ≤ N)
    (hZ' : ∀ t ∈ Set.Icc (0:ℝ) 2, (∀ r ∈ Set.Ico 0 t, Z r < M r) →
      ∀ s ∈ Set.Icc 0 t, d*(t-s) ≤ (M s-Z s) - (M t-Z t))
    (hY' : ∀ t ∈ Set.Icc 0 T, d*(T-t) ≤ F t-Y t ∧ F t-Y t ≤ 1/4)
    (hsmall : 2*((2*ν + 2*(∫ t in Set.Icc 0 T, e t) + κ)/d) + κ < 1/(4*N)) :
    ∃ u ∈ Set.Ico (0:ℝ) 2, Z u = M u ∧ (∀ r ∈ Set.Ico 0 u, Z r < M r) ∧
      |u-T| ≤ (2*ν + 2*(∫ t in Set.Icc 0 T, e t) + κ)/d ∧
      |Z u-Y T| ≤ 2*((2*ν + 2*(∫ t in Set.Icc 0 T, e t) + κ)/d) + κ ∧
      |Z u-Y T| < 1/(4*N) := by
  let E := 2*ν + 2*(∫ t in Set.Icc 0 T, e t) + κ
  let W := fun t => Y t + (M t-F t)
  have ht : T ≤ 2 := by linarith only [hT.2]
  have hκ' := (abs_nonneg _).trans (hκ T (Set.right_mem_Icc.mpr hT.1))
  have hscale : E/d < 1/(8*N) := by
    have heq : 1/(4*N) = 2*(1/(8*N)) := by ring
    rw [heq] at hsmall
    unfold E
    linarith only [hsmall,hκ']
  have hmain : ∀ s ∈ Set.Icc (0:ℝ) 2, ∀ t ∈ Set.Icc (0:ℝ) 2, |M s-M t| ≤ 2*|s-t| :=
    fun s hs t ht => by simpa [Real.dist_eq] using hM.lip.dist_le_mul s hs t ht
  have hc := hM.lip.continuousOn.sub (p.trailer_lip hcut i hZ).continuousOn
  have hstrip (t) (ht' : t ∈ Set.Icc 0 T) : 1/2+5/4*t < Y t - ν := by
    have hh := (hF 0 ⟨le_rfl,by norm_num⟩ t ⟨ht'.1,ht'.2.trans ht⟩ ht'.1).1
    linarith only [hh,hF₀,(hY' t ht').2,ht'.2,hT.2,hν']
  have hstop (u) (hu : u ∈ Set.Icc 0 T) (hpre : ∀ r ∈ Set.Ico 0 u, Z r < M r) :
      |W u-Z u| ≤ E := by
    have hsub : Set.Icc 0 u ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hu.2
    have hh := p.marked_gap H hm hs hn hcut A i hi hZ (hu.2.trans ht) (hY.mono hsub)
      hν h0 (he.mono_set hsub) (fun t ht' => hen t (hsub ht')) (fun t ht' => hstrip t (hsub ht'))
      (ae_restrict_of_ae_restrict_of_subset hsub ha) (hv u hu hpre) u (Set.right_mem_Icc.mpr hu.1)
    have hi' := setIntegral_mono_set he (ae_restrict_of_forall_mem measurableSet_Icc hen)
      hsub.eventuallyLE
    rw [show W u-Z u = (Y u-Z u)+(M u-F u) by unfold W; ring]
    exact (abs_add_le _ _).trans (add_le_add
      (hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi' zero_le_two))) (hκ u hu))
  have hclose (t) (ht' : t ∈ Set.Icc 0 T) : d*(T-t) ≤ M t-W t := by
    unfold W
    linarith only [(hY' t ht').1]
  obtain ⟨u,hu,hmeet',hpre,hu',_⟩ := absorption_before_two hd hN hscale hT
    hmain hc hle (show W T = M T by unfold W; rw [hmeet]; ring) hZ' hclose hstop
  have hf : |Z u-Y T| ≤ 2*(E/d)+κ := by
    rw [hmeet',hmeet]
    exact (abs_sub_le _ (M T) _).trans (add_le_add
      ((hmain _ ⟨hu.1,hu.2.le⟩ _ ⟨hT.1,ht⟩).trans (mul_le_mul_of_nonneg_left hu' zero_le_two))
      (hκ T (Set.right_mem_Icc.mpr hT.1)))
  exact ⟨u,hu,hmeet',hpre,hu',hf,hf.trans_lt hsmall⟩

end Complete
end Glass.Walk12.Chain

