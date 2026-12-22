import Weight12
import Paper.Sections.PassedAmount
import Paper.Sections.SolvedDesignated
import Paper.Sections.AllocationSigns

/-! Lower half of (9.6) for the twelve-page manuscript. We take H ≥ 2048
as a sufficient choice under the quarter-speed bands. The gate (8.1)
must contain the entire overlap, not just the meeting of the centres. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped NNReal
namespace Glass.Reverse12

variable {γ h a K H ω y z τ x t : ℝ} {X Y φ ma md B m R : ℝ → ℝ}

/-- Lower differential comparison for the signed acoustic balance,
before clipping the negative part. -/
structure LowerBalance (K H : ℝ) (m : ℝ → ℝ) : Prop where
  start : 0 ≤ m 0
  ac : AbsolutelyContinuousOnInterval m 0 H
  rate : ∃ r : ℝ → ℝ, IntervalIntegrable r volume 0 H ∧
    (∀ᵐ s ∂volume.restrict (Icc 0 H), r s * max (m s) 0 ≤ deriv m s) ∧
    (∫ s in (0:ℝ)..H, |r s|) ≤ K

theorem LowerBalance.keep (e : LowerBalance K H m) (ht : t ∈ Icc 0 H) :
    exp (-K)*m 0 ≤ m t ∧ max (m t) 0 = m t := by
  obtain ⟨r,hr,hd,hk⟩ := e.rate
  have hs := balance_lower (ht.1.trans ht.2) e.ac hr e.start hd t ht
  have hi : |∫ u in (0:ℝ)..t, r u| ≤ K :=
    (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
      ((intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ => abs_nonneg _) hr.abs).trans hk)
  exact ⟨(mul_le_mul_of_nonneg_right (exp_le_exp.mpr (abs_le.mp hi).1) e.start).trans hs.1,hs.2⟩

/-- The two centres with actual speeds in the bands of §8.1. -/
structure Flights (H z : ℝ) (X Y : ℝ → ℝ) : Prop where
  xl : ∃ L : ℝ≥0, LipschitzOnWith L X (Icc 0 H)
  yl : ∃ L : ℝ≥0, LipschitzOnWith L Y (Icc 0 H)
  start : Y 0 = H/2 + 32*z
  speed : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∃ v w : ℝ,
    HasDerivAt X v s ∧ HasDerivAt Y w s ∧ v ∈ Icc (3/4) (5/4) ∧ w ∈ Icc (-5/4) (-3/4)

theorem Flights.secants (e : Flights H z X Y) {s : ℝ}
    (hs : s ∈ Icc 0 H) (ht : t ∈ Icc 0 H) (hst : s ≤ t) :
    3/4*(t-s) ≤ X t-X s ∧ 3/4*(t-s) ≤ Y s-Y t ∧ Y s-Y t ≤ 5/4*(t-s) := by
  obtain ⟨_,hx⟩ := e.xl
  obtain ⟨_,hy⟩ := e.yl
  have h0 := (LipschitzWith.const (0:ℝ) (α := ℝ)).lipschitzOnWith (s := Icc 0 H)
  have h1 := secant_of_ae_speed (g := 3/4) hx h0 (by
    filter_upwards [e.speed] with u hu
    obtain ⟨v,w,hv,_,h,_⟩ := hu
    exact ⟨v,0,hv,hasDerivAt_const _ _,by linarith [h.1]⟩) s hs t ht hst
  have h2 := secant_of_ae_speed (g := 3/4) h0 hy (by
    filter_upwards [e.speed] with u hu
    obtain ⟨v,w,_,hw,_,h⟩ := hu
    exact ⟨0,w,hasDerivAt_const _ _,hw,by linarith [h.2]⟩) s hs t ht hst
  have h3 := secant_of_ae_speed (g := -5/4) hy h0 (by
    filter_upwards [e.speed] with u hu
    obtain ⟨v,w,_,hw,_,h⟩ := hu
    exact ⟨w,0,hw,hasDerivAt_const _ _,by linarith [h.1]⟩) s hs t ht hst
  exact ⟨by simpa using h1,by linarith only [h2],by linarith only [h3]⟩

theorem Flights.directions (e : Flights H z X Y) :
    MonotoneOn X (Icc 0 H) ∧ AntitoneOn Y (Icc 0 H) := by
  constructor
  · intro s hs t ht hst
    linarith [(e.secants hs ht hst).1]
  · intro s hs t ht hst
    linarith [(e.secants hs ht hst).2.1]

theorem Flights.final (e : Flights H z X Y) (hH : 2048 ≤ H) (hz : z ≤ 3) :
    Y H ≤ -32 := by
  have hh : 0 ≤ H := by linarith
  have hs := e.secants (left_mem_Icc.mpr hh) (right_mem_Icc.mpr hh) hh
  linarith only [hs.2.1,e.start,hH,hz]

/-- The time of passage is unique; constructing a target trajectory
through that prescribed point remains part of the fixed point problem. -/
theorem Flights.unique (e : Flights H z X Y) (hH : 2048 ≤ H)
    (hz : z ∈ Icc (-1) 3) (hy : y ∈ Icc (-1/8) (9/8)) :
    ∃! s, s ∈ Icc 0 H ∧ Y s = y := by
  have hh : 0 ≤ H := by linarith
  obtain ⟨_,hl⟩ := e.yl
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hh hl.continuousOn
    (show y ∈ Icc (Y H) (Y 0) from
      ⟨by linarith [e.final hH hz.2,hy.1],by linarith [e.start,hz.1,hy.2]⟩)
  refine ⟨s,⟨hs,he⟩,?_⟩
  rintro t ⟨ht,he'⟩
  rcases le_total s t with hst | hts
  · linarith [(e.secants hs ht hst).2.1]
  · linarith [(e.secants ht hs hts).2.1]

theorem Flights.gate (e : Flights H z X Y) (hH : 2048 ≤ H)
    (hz : z ∈ Icc (-1) 3) (hy : y ∈ Icc (-1/8) (9/8))
    (hw : 0 < ω) (hw' : ω ≤ 1/4) (hφ : IsLeafKernel φ) (ht : t ∈ Icc 0 H)
    (hx : |x-y| < ω/2)
    (hov : leafShape φ (ω^5) (x-X t)*leafShape φ (ω^5) (x-Y t) ≠ 0) :
    x + |t-H/2|/2 ≤ H/8 := by
  have hh := ht.1.trans ht.2
  have hs := e.secants (left_mem_Icc.mpr hh) ht ht.1
  have hd : |x-Y t| < ω^5 :=
    lt_of_not_ge fun h => hov (mul_eq_zero_of_right _ (leafShape_zero hφ (by positivity) h))
  have hr : ω^5 ≤ (1/4)^5 := pow_le_pow_left₀ hw.le hw' 5
  rcases le_total (t-H/2) 0 with h | h
  · rw [abs_of_nonpos h]
    linarith only [hs.2.2,e.start,hz.1,hy.2,(abs_lt.mp hx).2,(abs_lt.mp hd).1,hr,hw',hH]
  · rw [abs_of_nonneg h]
    linarith only [hs.2.1,e.start,hz.2,hy.2,hy.1,(abs_lt.mp hx).2,(abs_lt.mp hx).1,
      (abs_lt.mp hd).2,hr,hw',hH]


/-- Inputs for the designated a,d row at an active overlap. No
lower estimate for the stationary output v is included. -/
def ActiveAD (γ h a u d p q v : ℝ) : Prop :=
  ∃ (L O I S T : GasMatrix) (f : ℝ),
    f • rowColumn 1 L O I + v • S = T ∧
    NearCrossing h (rowColumn 1 L O I 0 1) (S 0 1) (rowColumn 1 L O I 2 2) (S 2 2) ∧
    0 ≤ L 2 2 ∧ O 2 2 = 0 ∧ I 2 2 = -deriv (jump γ) d ∧ S 2 2 = -1 ∧
    a*(u*p)*(d*q) ≤ -T 0 1 ∧ T 2 2 = 0

theorem ActiveAD.row {u d p q v : ℝ} (e : ActiveAD γ h a u d p q v) :
    DesignatedRow γ h a u d p q v := by
  obtain ⟨_,_,_,_,_,_,h1,h2,h3,h4,h5,h6,h7,h8⟩ := e
  exact matrix_designated h1 h2 h3 h4 h5 h6 h7 h8

/-- Local data for one assigned encounter. The receiving source may
include every other a,d encounter as well. The trajectories are compared
on the full reverse interval, with only a.e. velocity and rate laws. -/
structure Assigned (γ h a K H ω z y : ℝ) (φ X Y ma md B : ℝ → ℝ) : Prop where
  flight : Flights H z X Y
  through : ∀ t ∈ Icc 0 H, Y t = y → X t = y
  target : LowerBalance K H ma
  principal : LowerBalance K H md
  small : ∀ᵐ t ∂volume.restrict (Icc 0 H), md t ≤ 1/2
  source : ∀ᵐ t ∂volume.restrict (Icc 0 H),
    ∃ F : ℝ → ℝ, Integrable F ∧ (∫ x, F x) ≤ B t ∧
      ∀ᵐ x, 0 ≤ F x ∧ (|x-y| < ω/2 → x + |t-H/2|/2 ≤ H/8 →
        leafShape φ (ω^5) (x-X t)*leafShape φ (ω^5) (x-Y t) ≠ 0 →
        ActiveAD γ h a (ma t) (md t) (leafShape φ (ω^5) (x-X t))
          (leafShape φ (ω^5) (x-Y t)) (F x))

theorem Assigned.crossing (e : Assigned γ h a K H ω z y φ X Y ma md B)
    (hH : 2048 ≤ H) (hz : z ∈ Icc (-1) 3) (hy : y ∈ Icc (-1/8) (9/8))
    (hw : 0 < ω) (hw' : ω ≤ 1/4) (hφ : IsLeafKernel φ) :
    ∃ τ, CellCrossing γ h a (exp (-K)) (ma 0) (md 0) H (ω^5) (ω^5) ω y τ φ X Y ma md B := by
  obtain ⟨τ,⟨hτ,he⟩,_⟩ := e.flight.unique hH hz hy
  have hx := e.through τ hτ he
  have hh : 0 ≤ H := by linarith
  have hsub := (uIcc_of_le hh).subset
  obtain ⟨_,hl⟩ := e.flight.xl
  obtain ⟨_,hr⟩ := e.flight.yl
  obtain ⟨hd,hp⟩ := e.flight.directions
  have hrad : ω^5 ≤ ω*(1/4)^4 := by
    rw [show ω^5 = ω*ω^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hw' 4) hw.le
  refine ⟨τ,hτ,hx,he,hd,hp,(hl.mono hsub).absolutelyContinuousOnInterval,
    (hr.mono hsub).absolutelyContinuousOnInterval,?_,?_,?_,?_,?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      e.flight.speed] with s hs
    obtain ⟨v,w,hv,hw,hv',hw''⟩ := hs
    change deriv (X-Y) s ≤ 3
    rw [(hv.sub hw).deriv]
    linarith [hv'.2,hw''.1]
  · linarith only [hrad,hw',hd (left_mem_Icc.mpr hh) hτ hτ.1,hx,
      e.flight.start,hz.1,hy.2,hH]
  · linarith only [hrad,hw',hd hτ (right_mem_Icc.mpr hh) hτ.2,hx,
      e.flight.final hH hz.2,hy.1]
  · rw [max_self]
    linarith
  · filter_upwards [e.source,e.small,ae_restrict_mem measurableSet_Icc] with s hs hs' hmem
    obtain ⟨F,hF,hb,ha⟩ := hs
    refine ⟨(e.target.keep hmem).1,(e.principal.keep hmem).1,hs',F,hF,hb,?_⟩
    filter_upwards [ha] with u hu
    exact ⟨hu.1,fun hdist hneq => (hu.2 hdist
      (e.flight.gate hH hz hy hw hw' hφ hmem hdist hneq) hneq).row⟩

/-- The factor 12 in amountCoeff accounts for a crossing integral of
at least 1/3 and a stationary kernel at least 1/(4ω) on the cell. -/
theorem Assigned.density (e : Assigned γ h a K H ω z y φ X Y ma md B)
    (hg : 1 < γ) (hh : 0 < h) (ha : 0 < a)
    (hH : 2048 ≤ H) (hz : z ∈ Icc (-1) 3) (hy : y ∈ Icc (-1/8) (9/8))
    (hw : 0 < ω) (hw' : ω ≤ 1/4) (hφ : IsLeafKernel φ)
    (hc : StationaryBalance K H m R B) (ht : t ∈ Icc 0 H) (hx : |x-y| ≤ ω)
    (hpast : Y t < y-ω) :
    (md 0)^3 * ma 0 ≤ (amountCoeff γ h a K)⁻¹ * (ω*(m t*leafShape φ (2*ω) (x-y))) := by
  obtain ⟨τ,hcross⟩ := e.crossing hH hz hy hw hw' hφ
  have hd := stationary_amount_passed hg hh ha e.target.start e.principal.start hφ
    (by positivity) (by positivity) hw hx hcross hc ht hpast
  rw [le_inv_mul_iff₀ (amountCoeff_pos hg hh ha K),← mul_assoc,mul_comm ω]
  exact (div_le_iff₀ hw).mp hd



section Scheduled
open scoped Matrix.Norms.Operator

variable {N : ℕ} {Z : ℕ → ℝ} {P : ℕ → ℝ → ℝ} {b σ A W W₀ C : ℝ}

theorem Schedule.range_lower (hz : Schedule Z) (i : ℕ) (hi : 1 ≤ i) : -1 ≤ Z i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases le_or_gt i 2 with h | h
    · rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · rw [hz.first]; norm_num
      · exact hz.second.ge
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨a,c,⟨ha,_,hac,_⟩,_,hs,_⟩ := hz.step n (by omega)
    obtain ⟨j,hj,rfl⟩ := points_mem.mp ha
    linarith [ih (j+1) (by omega) (by omega)]

/-- A single contact cell in (9.1)–(9.3). The same receiving contact
and total source B must serve all N assigned interactions. -/
structure CellRun (γ h a K H ω b σ A W y : ℝ) (N : ℕ) (Z : ℕ → ℝ)
    (P : ℕ → ℝ → ℝ) (φ m R B : ℝ → ℝ) : Prop where
  schedule : Schedule Z
  count : 0 < N
  gas : 1 < γ
  reference : 0 < h
  bracket : 0 < a
  horizon : 2048 ≤ H
  width : 0 < ω
  narrow : ω ≤ 1/4
  mesh : ω ≤ 1/(N:ℝ)
  centre : y ∈ Icc (-1/8) (9/8)
  shape : IsLeafKernel φ
  contact : StationaryBalance K H m R B
  assignments : ∀ i, 1 ≤ i → i ≤ N → ∃ X ma md : ℝ → ℝ,
    Assigned γ h a K H ω (Z i) y φ X (P i) ma md B ∧
    ma 0 = targetMass b σ A W y Z i ∧ md 0 = b/(i:ℝ)^2

def contactDensity (m φ : ℝ → ℝ) (ω y t x : ℝ) :=
  m t*leafShape φ (2*ω) (x-y)

variable (e : CellRun γ h a K H ω b σ A W y N Z P φ m R B)

include e in
theorem CellRun.nonnegative (ht : t ∈ Icc 0 H) (x : ℝ) :
    0 ≤ contactDensity m φ ω y t x := by
  have hc := e.contact.passed ht
  have hnon := intervalIntegral.integral_nonneg_of_ae_restrict ht.1 hc.sign
  have hh := (birth_factor ht.1 hc.mass hc.start hc.rate hc.births hc.sign hc.ode hc.bound).1
  have hw := e.width
  exact mul_nonneg ((mul_nonneg (exp_pos _).le (add_nonneg hc.start hnon)).trans hh)
    (leafShape_nonneg e.shape (by positivity) _)

include e in
theorem CellRun.density_lower {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ N)
    (ht : t ∈ Icc 0 H) (hx : |x-y| ≤ ω)
    (hpast : 6*theta e.count Z (fun l => P l t) y ≤ y-P i t) :
    (b/(i:ℝ)^2)^3 * targetMass b σ A W y Z i ≤
      (amountCoeff γ h a K)⁻¹ * (ω*contactDensity m φ ω y t x) := by
  obtain ⟨X,ma,md,h,htarget,hprincipal⟩ := e.assignments i hi hi'
  have hθ : ω ≤ theta e.count Z (fun l => P l t) y :=
    le_min (by linarith [e.narrow]) (e.mesh.trans (le_max_left _ _))
  have hp : P i t < y-ω := by linarith [e.width]
  rw [← htarget,← hprincipal]
  exact h.density e.gas e.reference e.bracket e.horizon
    ⟨e.schedule.range_lower _ hi,e.schedule.range_bound _ hi⟩ e.centre e.width
    e.narrow e.shape e.contact ht hx hp

/- Constructor for the exact input used in Project12.integrated_projection.
Only the independent cut and bracket inputs remain on top of CellRun. -/
include e in
theorem CellRun.point {p Kcut α : ℝ} {D T : GasMatrix} (C : ℝ)
    (ht : t ∈ Icc 0 H) (hx : |x-y| ≤ ω) (hp : 0 ≤ p)
    (hbracket : α*p*contactDensity m φ ω y t x ≤ ‖T‖)
    (hcut : 0 < p → ω*‖D‖ ≤ Kcut*W*(theta e.count Z (fun l => P l t) y)^16) :
    CellPoint e.count Z (fun l => P l t) b σ A C Kcut (amountCoeff γ h a K)⁻¹ α y W ω
      p (contactDensity m φ ω y t x) D T :=
  ⟨e.centre.1,e.centre.2,hp,e.nonnegative ht x,hbracket,hcut,
    fun _ _ hi hi' => e.density_lower hi hi' ht hx⟩

include e in
theorem CellRun.terminal (hx : |x-y| ≤ ω) (hW : 0 ≤ W) (hbase : W₀ ≤ W)
    (hb : 0 < b) (hs : 0 < σ) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hsum : A ≤ C*(σ*b^3)^2)
    (hsmall : (1+C)*σ*(amountCoeff γ h a K)⁻¹ ≤ 1) :
    W₀/ω ≤ contactDensity m φ ω y H x := by
  obtain ⟨X,ma,md,hrow,htarget,hprincipal⟩ := e.assignments 1 le_rfl e.count
  have ht : H ∈ Icc 0 H := right_mem_Icc.mpr (by linarith [e.horizon])
  have hp : 6*theta e.count Z (fun l => P l H) y ≤ y-P 1 H := by
    have hθ : theta e.count Z (fun l => P l H) y ≤ 4 := min_le_left _ _
    linarith [hrow.flight.final e.horizon (e.schedule.range_bound 1 le_rfl),e.centre.1]
  have he := e.density_lower le_rfl e.count ht hx hp
  simp only [Nat.cast_one,one_pow,div_one] at he
  rw [div_le_iff₀ e.width,mul_comm]
  exact e.schedule.terminal_drop e.centre.2 hW hbase
    (mul_nonneg e.width.le (e.nonnegative ht x)) hb hs ha hc hsum hsmall he

include e in
theorem CellRun.terminal_sum {ι : Type*} [Fintype ι] (Y₀ c : ι → ℝ) (r : ι)
    (hy : Y₀ r = y) (hm : c r = m H) (hn : ∀ j, 0 ≤ c j)
    (hx : |x-y| ≤ ω/2) (hW : 0 ≤ W) (hbase : W₀ ≤ W)
    (hb : 0 < b) (hs : 0 < σ) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hsum : A ≤ C*(σ*b^3)^2)
    (hsmall : (1+C)*σ*(amountCoeff γ h a K)⁻¹ ≤ 1) :
    W₀/ω ≤ ∑ j, c j*leafShape φ (2*ω) (x-Y₀ j) := by
  have hw := e.width
  have ht := e.terminal (x := x) (by linarith) hW hbase hb hs ha hc hsum hsmall
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun j => c j*leafShape φ (2*ω) (x-Y₀ j))
    (fun j _ => mul_nonneg (hn j) (leafShape_nonneg e.shape (by positivity) _))
    (Finset.mem_univ r))
  rw [hy,hm]
  exact ht
end Scheduled

/-- Obtain the local row hypotheses from the same column control,
input column and matrix equation as solve_ad in Project12. -/
theorem ActiveAD.of_columns {V u d p q v g f : ℝ} {Z : ℝ → GasMatrix}
    {L O I S T : GasMatrix} (hc : ColumnControl γ V h Z) (hh : 0 < h)
    (hl : MassColumn γ V Z 1 0 (-1) 0 (4*shockCoeff γ*g^2) L)
    (ho : MassColumn γ V Z (-1) 0 (-1) 0 0 O)
    (hi : MassColumn γ V Z (-1) 0 (-1) (-deriv (jump γ) d) (-deriv (jump γ) d) I)
    (hs : MassColumn γ V Z 0 (-1) 0 (-1) (-1) S)
    (he : f • rowColumn 1 L O I + v • S = T)
    (hz : a*(u*p)*(d*q) ≤ -T 0 1) (ht : T 2 2 = 0) :
    ActiveAD γ h a u d p q v := by
  have eq {x c : ℝ} (hx : x ∈ Icc c c) : x = c := le_antisymm hx.2 hx.1
  exact ⟨L,O,I,S,T,f,he,hc.near hh (Or.inr rfl) hl ho hi hs,(hc hl).2.2.1.1,
    eq (hc ho).2.2.1,eq (hc hi).2.2.1,eq (hc hs).2.2.1,hz,ht⟩
end Glass.Reverse12
#print axioms Glass.Reverse12.Flights.gate
#print axioms Glass.Reverse12.Assigned.crossing
#print axioms Glass.Reverse12.Assigned.density
#print axioms Glass.Reverse12.CellRun.density_lower
#print axioms Glass.Reverse12.CellRun.point
#print axioms Glass.Reverse12.CellRun.terminal

#print axioms Glass.Reverse12.CellRun.terminal_sum
#print axioms Glass.Reverse12.ActiveAD.of_columns
