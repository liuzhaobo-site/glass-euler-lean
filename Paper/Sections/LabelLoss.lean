import Paper.Sections.RowCost
import Paper.Sections.AllocationSigns

/-! §7.4. Only participants can lose mass, except for the compensator
in the k,d row. In the a,d row the stationary allocation is a gain. -/
noncomputable section
open MeasureTheory Set Real
namespace Glass

section Row
variable {ι : Type*} {a b c d : ι → ℝ} {D h f y K q p : ℝ} {l : ι}

theorem row_lower_positive (ha : 0 ≤ a l) (hb : 0 ≤ b l)
    (hc : 0 ≤ c l) (hd : 0 ≤ d l) (hh : 0 ≤ h) (hD : D = 0 ∨ D = 1)
    (hs : 0 ≤ f) (hf : |f| ≤ K*q*p) (hy : |y| ≤ 18*h*|f|) :
    -(D*c l+18*h*d l)*(K*q*p) ≤ rowAllocation a b c d D f y l := by
  have h₀ : 0 ≤ D := by rcases hD with rfl|rfl <;> norm_num
  have hf' := (le_abs_self f).trans hf
  have hy' := (abs_le.mp (hy.trans
    (mul_le_mul_of_nonneg_left hf (by positivity)))).1
  unfold rowAllocation
  linarith only [mul_nonneg ha hs, mul_nonneg hb (mul_nonneg (by positivity : 0 ≤ 1+D) hs),
    mul_le_mul_of_nonneg_left hf' (mul_nonneg hc h₀), mul_le_mul_of_nonneg_left hy' hd]

theorem row_lower_ad (ha : 0 ≤ a l) (hb : 0 ≤ b l)
    (hc : 0 ≤ c l) (hd : 0 ≤ d l) (hD : D = 0 ∨ D = 1)
    (hs : 0 ≤ f) (hf : |f| ≤ K*q*p) (hy : 0 ≤ y) :
    -(D*c l)*(K*q*p) ≤ rowAllocation a b c d D f y l := by
  have h₀ : 0 ≤ D := by rcases hD with rfl|rfl <;> norm_num
  unfold rowAllocation
  linarith only [mul_nonneg ha hs, mul_nonneg hb (mul_nonneg (by positivity : 0 ≤ 1+D) hs),
    mul_le_mul_of_nonneg_left ((le_abs_self f).trans hf) (mul_nonneg hc h₀), mul_nonneg hd hy]

theorem row_lower_negative (ha : 0 ≤ a l) (hb : 0 ≤ b l)
    (hd : 0 ≤ d l) (hh : 0 ≤ h) (hD : D = 0)
    (hf : |f| ≤ K*q*p) (hy : |y| ≤ 18*h*|f|) :
    -(a l+b l+18*h*d l)*(K*q*p) ≤ rowAllocation a b c d D f y l := by
  have hy' := (abs_le.mp (hy.trans
    (mul_le_mul_of_nonneg_left hf (by positivity)))).1
  simp only [rowAllocation,hD,add_zero,one_mul,zero_mul,mul_zero,sub_zero]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hf).1 ha,
    mul_le_mul_of_nonneg_left (abs_le.mp hf).1 hb, mul_le_mul_of_nonneg_left hy' hd]

end Row

inductive LossKind where
  | ad
  | ak
  | kd

structure LossRow (ι : Type*) where
  kind : LossKind
  a : ι → ℝ
  b : ι → ℝ
  c : ι → ℝ
  d : ι → ℝ
  D : ℝ
  q : ℝ
  p : ℝ
  f : ℝ
  y : ℝ

namespace LossRow
variable {ι : Type*} (R : LossRow ι)

def amount (l : ι) := rowAllocation R.a R.b R.c R.d R.D R.f R.y l

/-- In k,d the a slot is reserved for a compensator. Here the label
under consideration is not charged to that slot. -/
def leftLoss (h : ℝ) (l : ι) : ℝ :=
  match R.kind with
  | .ad | .ak => 0
  | .kd => 18*h*R.d l

def rightLoss (h : ℝ) (l : ι) : ℝ :=
  match R.kind with
  | .ad => R.D*R.c l
  | .ak => 18*h*R.d l
  | .kd => R.b l

def rate (h K φ : ℝ) (l : ι) : ℝ :=
  K*φ*(R.leftLoss h l*R.p + R.rightLoss h l*R.q)

/-- Row estimates and routing, before any conclusion on the label's balance.
The shape φ is that of this label, not of its crossing partner. -/
structure Inputs [Fintype ι] (h K m φ : ℝ) (l : ι) : Prop where
  splitA : SplitLaw R.a
  splitB : SplitLaw R.b
  splitC : SplitLaw R.c
  splitD : SplitLaw R.d
  qnonneg : 0 ≤ R.q
  pnonneg : 0 ≤ R.p
  acoustic : |R.f| ≤ K*R.q*R.p
  stationary : |R.y| ≤ 18*h*|R.f|
  ad : R.kind = .ad → (R.D = 0 ∨ R.D = 1) ∧ 0 ≤ R.f ∧ 0 ≤ R.y
  ak : R.kind = .ak → R.D = 0 ∧ 0 ≤ R.f
  kd : R.kind = .kd → R.D = 0 ∧ R.f ≤ 0 ∧ R.a l = 0
  left : 0 < R.leftLoss h l → R.q = max m 0 * φ
  right : 0 < R.rightLoss h l → R.p = max m 0 * φ

variable [Fintype ι] {R : LossRow ι} {h K m φ : ℝ} {l : ι}

theorem Inputs.row (hr : R.Inputs h K m φ l) (hh : 0 ≤ h) :
    0 ≤ R.leftLoss h l ∧ 0 ≤ R.rightLoss h l ∧
    -(R.leftLoss h l + R.rightLoss h l) * (K*R.q*R.p) ≤ R.amount l := by
  have ha := hr.splitA.1 l
  have hb := hr.splitB.1 l
  have hc := hr.splitC.1 l
  have hd := hr.splitD.1 l
  cases he : R.kind with
  | ad =>
    obtain ⟨hD,hf,hy⟩ := hr.ad he
    have h₀ : 0 ≤ R.D := by rcases hD with e|e <;> simp [e]
    simp only [leftLoss,rightLoss,he,zero_add,amount]
    exact ⟨le_rfl,mul_nonneg h₀ hc,row_lower_ad ha hb hc hd hD hf hr.acoustic hy⟩
  | ak =>
    obtain ⟨hD,hf⟩ := hr.ak he
    have hy := row_lower_positive ha hb hc hd hh (Or.inl hD) hf hr.acoustic hr.stationary
    simp only [leftLoss,rightLoss,he,zero_add,amount]
    exact ⟨le_rfl,by positivity,by simpa only [hD,zero_mul,zero_add] using hy⟩
  | kd =>
    obtain ⟨hD,_,he'⟩ := hr.kd he
    have hy := row_lower_negative (c := R.c) ha hb hd hh hD hr.acoustic hr.stationary
    simp only [leftLoss,rightLoss,he,amount]
    rw [add_comm (18*h*R.d l)]
    exact ⟨by positivity,hb,by simpa only [he',zero_add] using hy⟩

theorem Inputs.loss (hr : R.Inputs h K m φ l) (hh : 0 ≤ h) :
    -R.rate h K φ l * max m 0 ≤ R.amount l := by
  obtain ⟨hl,hr',ha⟩ := hr.row hh
  have hq : R.leftLoss h l * R.q = R.leftLoss h l * (max m 0 * φ) := by
    rcases hl.eq_or_lt with he|he
    · rw [←he,zero_mul,zero_mul]
    · rw [hr.left he]
  have hp : R.rightLoss h l * R.p = R.rightLoss h l * (max m 0 * φ) := by
    rcases hr'.eq_or_lt with he|he
    · rw [←he,zero_mul,zero_mul]
    · rw [hr.right he]
  apply le_trans _ ha
  unfold rate
  exact le_of_eq (by linear_combination K*R.p*hq + K*R.q*hp)

theorem Inputs.rate_nonneg (hr : R.Inputs h K m φ l) (hh : 0 ≤ h)
    (hK : 0 ≤ K) (hφ : 0 ≤ φ) : 0 ≤ R.rate h K φ l :=
  mul_nonneg (mul_nonneg hK hφ) (add_nonneg (mul_nonneg (hr.row hh).1 hr.pnonneg)
    (mul_nonneg (hr.row hh).2.1 hr.qnonneg))

end LossRow

variable {ι κ : Type*} [Fintype ι] {h K m φ : ℝ} {l : ι}

theorem label_loss (hh : 0 ≤ h) (I : Finset κ) (F : κ → LossRow ι)
    (hin : ∀ i ∈ I, (F i).Inputs h K m φ l) :
    -(∑ i ∈ I, (F i).rate h K φ l) * max m 0 ≤ ∑ i ∈ I, (F i).amount l := by
  rw [← Finset.sum_neg_distrib,Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => (hin i hi).loss hh

/-- Spatial integration leaves the balance factor outside the integral. -/
theorem label_space_loss (hh : 0 ≤ h) (I : Finset κ) (F : ℝ → κ → LossRow ι)
    (ψ : ℝ → ℝ)
    (hin : ∀ᵐ x, ∀ i ∈ I, (F x i).Inputs h K m (ψ x) l)
    (hr : Integrable (fun x => ∑ i ∈ I, (F x i).rate h K (ψ x) l))
    (ha : Integrable (fun x => ∑ i ∈ I, (F x i).amount l)) :
    -(∫ x, ∑ i ∈ I, (F x i).rate h K (ψ x) l) * max m 0 ≤
      ∫ x, ∑ i ∈ I, (F x i).amount l := by
  rw [← integral_neg,← integral_mul_const]
  exact integral_mono_ae (hr.neg.mul_const _) ha (hin.mono fun x hx => label_loss hh I (F x) hx)

def labelRate (h K : ℝ) (I : Finset κ) (F : ℝ → ℝ → κ → LossRow ι)
    (ψ : ℝ → ℝ → ℝ) (l : ι) (t : ℝ) : ℝ :=
  ∫ x, ∑ i ∈ I, (F t x i).rate h K (ψ t x) l

/-- The time derivative is the integrated sum of the signed rows. Each
participant may have zero mass, and the active label starts at any time s. -/
theorem label_balance_lower {s H : ℝ} (hs : s ≤ H) (hh : 0 ≤ h)
    {b : ℝ → ℝ} (hb : AbsolutelyContinuousOnInterval b s H) (h₀ : 0 ≤ b s)
    (I : Finset κ) (F : ℝ → ℝ → κ → LossRow ι) (ψ : ℝ → ℝ → ℝ)
    (hr : IntervalIntegrable (labelRate h K I F ψ l) volume s H)
    (hin : ∀ᵐ t ∂volume.restrict (Icc s H),
      (∀ᵐ x, ∀ i ∈ I, (F t x i).Inputs h K (b t) (ψ t x) l) ∧
      Integrable (fun x => ∑ i ∈ I, (F t x i).rate h K (ψ t x) l) ∧
      Integrable (fun x => ∑ i ∈ I, (F t x i).amount l) ∧
      deriv b t = ∫ x, ∑ i ∈ I, (F t x i).amount l) :
    ∀ t ∈ Icc s H, exp (-(∫ u in s..t, labelRate h K I F ψ l u)) * b s ≤ b t ∧
      max (b t) 0 = b t := by
  have hd : ∀ᵐ t ∂volume.restrict (Icc s H),
      -labelRate h K I F ψ l t * max (b t) 0 ≤ deriv b t := by
    filter_upwards [hin] with t ht
    rw [ht.2.2.2]
    exact label_space_loss hh I (F t) (ψ t) ht.1 ht.2.1 ht.2.2.1
  intro t ht
  simpa only [intervalIntegral.integral_neg] using
    balance_lower (r := fun u => -labelRate h K I F ψ l u) hs hb hr.neg h₀ hd t ht

end Glass
