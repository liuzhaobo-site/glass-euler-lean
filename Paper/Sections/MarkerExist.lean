import Paper.Sections.Marker
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Integral marker trajectories on a finite time interval with an arbitrary
anchor. A symmetric exponential weight treats both time directions together. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal Topology
namespace Glass
variable {T s t : ℝ} {F G : ℝ → ℝ → ℝ} {X Y : ℝ → ℝ} {K : ℝ≥0}

private def wt (K : ℝ≥0) (s t : ℝ) :=
  exp (2*(K:ℝ)*(t-s)) + exp (-(2*(K:ℝ)*(t-s)))

private theorem wt_pos (K : ℝ≥0) (s t : ℝ) : 0 < wt K s t := by unfold wt; positivity

private theorem wt_cont (K : ℝ≥0) (s : ℝ) : Continuous (wt K s) := by unfold wt; fun_prop

private theorem wt_integral (K : ℝ≥0) (s t : ℝ) :
    (∫ r in uIoc s t, (2*(K:ℝ))*wt K s r) ≤ wt K s t := by
  let H := fun r => exp (2*(K:ℝ)*(r-s)) - exp (-(2*(K:ℝ)*(r-s)))
  have h (r : ℝ) : HasDerivAt H ((2*(K:ℝ))*wt K s r) r := by
    have hd := ((hasDerivAt_id' r).sub_const s).const_mul (2*(K:ℝ))
    convert hd.exp.sub hd.neg.exp using 1
    simp only [wt,Pi.neg_apply]
    ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t)
    (fun r _ => h r) ((continuous_const.mul (wt_cont K s)).intervalIntegrable _ _)
  rw [show H s = 0 by simp [H],sub_zero] at hI
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs, ← intervalIntegral.norm_integral_eq_norm_integral_uIoc,hI,
    Real.norm_eq_abs]
  unfold H wt
  exact (abs_sub _ _).trans_eq (by rw [abs_of_pos (exp_pos _),abs_of_pos (exp_pos _)])

private theorem wt_bound (K : ℝ≥0) (s t : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    (∫ r in uIoc s t, (K:ℝ) * (wt K s r * D)) ≤ (1/2)*D*wt K s t := by
  have h (r : ℝ) : (K:ℝ) * (wt K s r * D) = (1/2)*D*((2*(K:ℝ))*wt K s r) := by ring
  simp_rw [h]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (wt_integral K s t) (by positivity)

private theorem marker_eval_integrable {B : ℝ} (hm : ∀ x, Measurable fun r => F r x)
    (hl : ∀ r ∈ Icc 0 T, LipschitzWith K (F r))
    (hb : ∀ r ∈ Icc 0 T, ∀ x, |F r x| ≤ B)
    (hx : Continuous X) : IntegrableOn (fun r => F r (X r)) (Icc 0 T) := by
  classical
  let V := fun x r => (Icc 0 T).indicator (fun u => F u x) r
  have hV : Measurable (Function.uncurry V) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun r => ?_)
      (fun x => (hm x).indicator measurableSet_Icc)
    by_cases hr : r ∈ Icc 0 T
    · simpa only [V,indicator_of_mem hr] using (hl r hr).continuous
    · simp only [V,indicator_of_notMem hr]
      exact continuous_const
  have h : IntegrableOn (fun r => V (X r) r) (Icc 0 T) := by
    refine (integrableOn_const (s := Icc 0 T) (C := B) (by simp)).mono'
      (hV.comp (hx.measurable.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    simpa only [Real.norm_eq_abs,V,indicator_of_mem hr] using hb r hr (X r)
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact indicator_of_mem hr _

private def expand (hT : 0 ≤ T) (K : ℝ≥0) (s : ℝ) (z : C(Icc 0 T, ℝ)) (r : ℝ) :=
  wt K s r * z (projIcc 0 T hT r)

private theorem expand_cont (hT : 0 ≤ T) (K : ℝ≥0) (s : ℝ) (z : C(Icc 0 T, ℝ)) :
    Continuous (expand hT K s z) :=
  (wt_cont K s).mul (z.continuous.comp continuous_projIcc)

/-- A bounded, time-measurable field uniformly Lipschitz in space admits
a trajectory through any prescribed point of the closed time interval. -/
theorem marker_exists {B : ℝ} (hm : ∀ x, Measurable fun r => F r x)
    (hl : ∀ r ∈ Icc 0 T, LipschitzWith K (F r))
    (hb : ∀ r ∈ Icc 0 T, ∀ x, |F r x| ≤ B) (hs : s ∈ Icc 0 T) (b : ℝ) :
    ∃ X, MarkerFlow T F X ∧ X s = b := by
  have hT := hs.1.trans hs.2
  let V := fun (z : C(Icc 0 T, ℝ)) r => F r (expand hT K s z r)
  have hi (z : C(Icc 0 T, ℝ)) : IntervalIntegrable (V z) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (marker_eval_integrable hm hl hb (expand_cont hT K s z))
  have hi' (z : C(Icc 0 T, ℝ)) {u v : ℝ} (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) :
      IntervalIntegrable (V z) volume u v :=
    (hi z).mono_set (by rw [uIcc_of_le hT]; exact uIcc_subset_Icc hu hv)
  let P : C(Icc 0 T, ℝ) → C(Icc 0 T, ℝ) := fun z =>
    ⟨fun t => (b + ∫ r in s..t, V z r) / wt K s t, by
      have hc := intervalIntegral.continuousOn_primitive_interval' (hi z)
        (show s ∈ uIcc 0 T by rwa [uIcc_of_le hT])
      rw [uIcc_of_le hT] at hc
      exact (continuous_const.add (hc.domRestrict)).div
        ((wt_cont K s).comp continuous_subtype_val) (fun t => (wt_pos K s t).ne')⟩
  have hp : ContractingWith (1/2 : ℝ≥0) P := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro z w
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro t
    rw [Real.dist_eq,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    change |(b + ∫ r in s..t, V z r) / wt K s t -
      (b + ∫ r in s..t, V w r) / wt K s t| ≤ _
    rw [← sub_div, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      (hi' z hs t.2) (hi' w hs t.2),abs_div,abs_of_pos (wt_pos K s t),
      div_le_iff₀ (wt_pos K s t),← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    apply le_trans _ (wt_bound K s t (dist_nonneg (x := z) (y := w)))
    have hbound : Continuous (fun r => (K:ℝ)*(wt K s r * dist z w)) :=
      continuous_const.mul ((wt_cont K s).mul continuous_const)
    refine setIntegral_mono_on ((hi' z hs t.2).sub (hi' w hs t.2)).norm.def'
      (hbound.intervalIntegrable _ _).def' measurableSet_uIoc ?_
    intro r hr
    have hr' := uIcc_subset_Icc hs t.2 (uIoc_subset_uIcc hr)
    have h := (hl r hr').dist_le_mul (expand hT K s z r) (expand hT K s w r)
    rw [Real.dist_eq,Real.dist_eq] at h
    rw [Real.norm_eq_abs]
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    rw [expand,expand,← mul_sub,abs_mul,abs_of_pos (wt_pos K s r),← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (wt_pos K s r).le
  let z := hp.fixedPoint P
  have hz : P z = z := hp.fixedPoint_isFixedPt
  have he (u : ℝ) (hu : u ∈ Icc 0 T) :
      expand hT K s z u = b + ∫ r in s..u, V z r := by
    rw [expand,projIcc_of_mem hT hu, ← congrArg (fun f : C(Icc 0 T, ℝ) => f ⟨u,hu⟩) hz]
    exact mul_div_cancel₀ _ (wt_pos K s u).ne'
  refine ⟨expand hT K s z,?_,by rw [he s hs,intervalIntegral.integral_same,add_zero]⟩
  intro u hu v hv _
  refine ⟨hi' z hu hv,?_⟩
  rw [he _ hv,he _ hu,add_sub_add_left_eq_sub]
  exact sub_eq_iff_eq_add'.mpr
    (intervalIntegral.integral_add_adjacent_intervals (hi' z hs hu) (hi' z hu hv)).symm

theorem MarkerFlow.between (hx : MarkerFlow T F X) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun r => F r (X r)) volume s t ∧
    X t - X s = ∫ r in s..t, F r (X r) := by
  rcases le_total s t with h|h
  · exact hx s hs t ht h
  obtain ⟨hi,he⟩ := hx t ht s hs h
  exact ⟨hi.symm, by rw [intervalIntegral.integral_symm,← he,neg_sub]⟩

theorem MarkerFlow.time_bound {B : ℝ} (hx : MarkerFlow T F X)
    (hb : ∀ r ∈ Icc 0 T, ∀ x, |F r x| ≤ B) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |X t-X s| ≤ B*|t-s| := by
  rw [(hx.between hs ht).2,← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => by
    rw [Real.norm_eq_abs]
    exact hb r (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr)) _

/-- An integrable envelope of the spatially uniform difference suffices.
The estimate applies to arbitrary trajectories, including those specified at a final time. -/
theorem marker_stability {e : ℝ → ℝ} (hx : MarkerFlow T F X) (hy : MarkerFlow T G Y)
    (hl : ∀ r ∈ Icc 0 T, LipschitzWith K (F r)) (he : IntegrableOn e (Icc 0 T))
    (hd : ∀ᵐ r ∂volume.restrict (Icc 0 T), ∀ x, |F r x - G r x| ≤ |e r|)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |X t - Y t| ≤ 2 * (|X s - Y s| + ∫ r in Icc 0 T, |e r|) *
      (exp (2*(K:ℝ)*(t-s)) + exp (-(2*(K:ℝ)*(t-s)))) := by
  let D := fun r => |X r - Y r| / wt K s r
  have hT := hs.1.trans hs.2
  have hc : ContinuousOn D (Icc 0 T) :=
    ((hx.continuous hT).sub (hy.continuous hT)).abs.div (wt_cont K s).continuousOn
      (fun r _ => (wt_pos K s r).ne')
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s,hs⟩ hc
  have hD (r : ℝ) (hr : r ∈ Icc 0 T) : |X r - Y r| ≤ wt K s r * D p := by
    rw [mul_comm]
    exact (div_le_iff₀ (wt_pos K s r)).mp (hmax hr)
  have hsub := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs hp)
  obtain ⟨hi,hX⟩ := hx.between hs hp
  obtain ⟨hj,hY⟩ := hy.between hs hp
  have h0 : 0 ≤ D p := div_nonneg (abs_nonneg _) (wt_pos K s p).le
  have hP : |(X p - X s) - (Y p - Y s)| ≤
      (1/2)*D p*wt K s p + ∫ r in Icc 0 T, |e r| := by
    rw [hX,hY,← intervalIntegral.integral_sub hi hj,← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    have hw : IntegrableOn (fun r => (K:ℝ)*(wt K s r * D p)) (uIoc s p) :=
      ((continuous_const.mul ((wt_cont K s).mul continuous_const)).intervalIntegrable s p).def'
    have hev : IntegrableOn (fun r => |e r|) (Icc 0 T) := he.abs
    have hb := add_le_add (wt_bound K s p h0)
      (setIntegral_mono_set hev (Eventually.of_forall fun r => abs_nonneg _)
        (Eventually.of_forall hsub))
    apply le_trans _ hb
    rw [← integral_add hw (hev.mono_set hsub)]
    apply integral_mono_ae (hi.sub hj).norm.def' (hw.add (hev.mono_set hsub))
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      Filter.Eventually.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)) hd] with r hr hr'
    have h := (hl r (hsub hr)).dist_le_mul (X r) (Y r)
    rw [Real.dist_eq,Real.dist_eq] at h
    rw [Real.norm_eq_abs]
    exact (abs_sub_le _ (F r (Y r)) _).trans (add_le_add
      (h.trans (mul_le_mul_of_nonneg_left (hD r (hsub hr)) K.coe_nonneg)) (hr' _))
  have hwp : 1 ≤ wt K s p := by
    unfold wt
    rcases le_total 0 (2*(K:ℝ)*(p-s)) with h|h
    · exact (one_le_exp_iff.mpr h).trans (le_add_of_nonneg_right (exp_pos _).le)
    · exact (one_le_exp_iff.mpr (neg_nonneg.mpr h)).trans (le_add_of_nonneg_left (exp_pos _).le)
  have hmul := le_mul_of_one_le_right h0 hwp
  have heq : D p * wt K s p = |X p - Y p| := div_mul_cancel₀ _ (wt_pos K s p).ne'
  have htri := abs_add_le ((X p - X s) - (Y p - Y s)) (X s - Y s)
  rw [show (X p-X s)-(Y p-Y s)+(X s-Y s) = X p-Y p by ring] at htri
  apply (hD t ht).trans
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (wt_pos K s t).le
  linarith only [hP,hmul,heq,htri]

theorem marker_eq {hx : MarkerFlow T F X} {hy : MarkerFlow T F Y}
    (hl : ∀ r ∈ Icc 0 T, LipschitzWith K (F r)) (hs : s ∈ Icc 0 T) (h : X s = Y s) :
    EqOn X Y (Icc 0 T) := by
  intro t ht
  have h' := marker_stability (e := fun _ => 0) hx hy hl (by simp)
    (by simp) hs ht
  simpa [h,sub_eq_zero] using h'

variable {A : Type*} [TopologicalSpace A] {V : A → ℝ → ℝ → ℝ} {Z : A → ℝ → ℝ}
  {e : A → A → ℝ → ℝ} {u b : A → ℝ} {B : ℝ}

/-- Continuous dependence at every fixed observation time, allowing the
prescribed time and location to vary continuously with the trial. -/
theorem marker_continuous (hZ : ∀ a, MarkerFlow T (V a) (Z a))
    (hl : ∀ a r, r ∈ Icc 0 T → LipschitzWith K (V a r))
    (hb : ∀ a r, r ∈ Icc 0 T → ∀ x, |V a r x| ≤ B)
    (he : ∀ a z, IntegrableOn (e a z) (Icc 0 T))
    (hd : ∀ a z, ∀ᵐ r ∂volume.restrict (Icc 0 T), ∀ x, |V a r x - V z r x| ≤ |e a z r|)
    (hm : ∀ a, Tendsto (fun z => ∫ r in Icc 0 T, |e a z r|) (𝓝 a) (𝓝 0))
    (hu : Continuous u) (hu' : ∀ a, u a ∈ Icc 0 T) (hc : Continuous b)
    (h0 : ∀ a, Z a (u a) = b a) (ht : t ∈ Icc 0 T) :
    Continuous fun a => Z a t := by
  rw [continuous_iff_continuousAt]
  intro a
  change Tendsto (fun z => Z z t) (𝓝 a) (𝓝 (Z a t))
  rw [tendsto_iff_dist_tendsto_zero]
  have hw := (wt_pos K (u a) t).le
  have hlim : Tendsto (fun z => 2 * (|b a-b z| + B*|u a-u z| +
      ∫ r in Icc 0 T, |e a z r|) * wt K (u a) t) (𝓝 a) (𝓝 0) := by
    have h₁ := ((tendsto_const_nhds (x := b a)).sub (hc.tendsto a)).abs
    have h₂ := ((tendsto_const_nhds (x := u a)).sub (hu.tendsto a)).abs
    simpa using (((h₁.add (h₂.const_mul B)).add (hm a)).const_mul 2).mul_const (wt K (u a) t)
  apply squeeze_zero (fun _ => dist_nonneg) _ hlim
  intro z
  rw [dist_comm,Real.dist_eq]
  apply (marker_stability (hZ a) (hZ z) (hl a) (he a z) (hd a z) (hu' a) ht).trans
  apply mul_le_mul_of_nonneg_right _ hw
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply add_le_add_left
  rw [h0 a]
  apply (abs_sub_le _ (b z) _).trans
  apply add_le_add_right
  rw [← h0 z, abs_sub_comm]
  exact (hZ z).time_bound (hb z) (hu' z) (hu' a)

/-- A continuous family in the pointwise topology. Beyond the time interval
the trajectories are extended by their endpoint values. -/
theorem marker_family (hT : 0 ≤ T) (hM : ∀ a x, Measurable fun r => V a r x)
    (hl : ∀ a r, r ∈ Icc 0 T → LipschitzWith K (V a r))
    (hb : ∀ a r, r ∈ Icc 0 T → ∀ x, |V a r x| ≤ B)
    (he : ∀ a z, IntegrableOn (e a z) (Icc 0 T))
    (hd : ∀ a z, ∀ᵐ r ∂volume.restrict (Icc 0 T), ∀ x, |V a r x - V z r x| ≤ |e a z r|)
    (hm : ∀ a, Tendsto (fun z => ∫ r in Icc 0 T, |e a z r|) (𝓝 a) (𝓝 0))
    (hu : Continuous u) (hu' : ∀ a, u a ∈ Icc 0 T) (hc : Continuous b) :
    ∃ Y : A → ℝ → ℝ, Continuous Y ∧ ∀ a, MarkerFlow T (V a) (Y a) ∧ Y a (u a) = b a := by
  choose Z hZ h0 using fun a => marker_exists (hM a) (hl a) (hb a) (hu' a) (b a)
  let Y := fun a r => Z a (projIcc 0 T hT r)
  have hy (a) {r : ℝ} (hr : r ∈ Icc 0 T) : Y a r = Z a r := by
    unfold Y
    rw [projIcc_of_mem hT hr]
  refine ⟨Y,continuous_pi (fun r => marker_continuous (Z := Z) (t := ↑(projIcc 0 T hT r)) hZ hl hb he hd hm hu hu' hc h0
    (projIcc 0 T hT r).2),?_⟩
  intro a
  refine ⟨?_,(hy a (hu' a)).trans (h0 a)⟩
  intro s hs t ht hst
  obtain ⟨hi,h⟩ := hZ a s hs t ht hst
  have heq : EqOn (fun r => V a r (Y a r)) (fun r => V a r (Z a r)) (uIcc s t) :=
    fun r hr => congrArg (V a r) (hy a (uIcc_subset_Icc hs ht hr))
  refine ⟨(intervalIntegrable_congr (heq.mono uIoc_subset_uIcc)).mpr hi,?_⟩
  rwa [hy a hs,hy a ht,intervalIntegral.integral_congr heq]

theorem MarkerFlow.lower {m : ℝ} (hx : MarkerFlow T F X)
    (hb : ∀ r ∈ Icc 0 T, ∀ x, m ≤ F r x) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hst : s ≤ t) : m*(t-s) ≤ X t - X s := by
  obtain ⟨hi,he'⟩ := hx s hs t ht hst
  have h := intervalIntegral.integral_mono_on hst (intervalIntegrable_const (c := m)) hi
    (fun r hr => hb r (Icc_subset_Icc hs.1 ht.2 hr) _)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm,← he'] at h
  exact h

/-- First meetings with the ordered interior boundaries are strictly ordered
and depend continuously on the trial, without time differentiability. -/
theorem marker_hit {m : ℝ} {n : ℕ} {x : Fin n → ℝ} (hT : 0 ≤ T) (hm : 0 < m)
    (hZ : ∀ a, MarkerFlow T (V a) (Z a)) (hc : Continuous Z)
    (hv : ∀ a r, r ∈ Icc 0 T → ∀ y, m ≤ V a r y) (h0 : ∀ a, Z a 0 = 0)
    (hx : ∀ i, x i ∈ Ioc 0 (m*T)) (hxi : StrictMono x) :
    ∃ t : A → Fin n → ℝ, Continuous t ∧ ∀ a, StrictMono (t a) ∧
      ∀ i, t a i ∈ Ioc 0 T ∧ Z a (t a i) = x i := by
  have hlo := left_mem_Icc.mpr hT
  have hhi := right_mem_Icc.mpr hT
  have hmono (a) : StrictMonoOn (Z a) (Icc 0 T) := by
    intro s hs t ht hst
    exact sub_pos.mp ((mul_pos hm (sub_pos.mpr hst)).trans_le
      ((hZ a).lower (hv a) hs ht hst.le))
  have hreach (a) (i) : ∃ r ∈ Ioc 0 T, Z a r = x i := by
    have hb := (hZ a).lower (hv a) hlo hhi hT
    rw [h0 a,sub_zero,sub_zero] at hb
    obtain ⟨r,hr,he'⟩ := intermediate_value_Icc hT ((hZ a).continuous hT)
      (show x i ∈ Icc (Z a 0) (Z a T) from
        ⟨by rw [h0 a]; exact (hx i).1.le,(hx i).2.trans hb⟩)
    have hr' := ((hmono a).lt_iff_lt hlo hr).mp
      (by rw [h0 a,he']; exact (hx i).1)
    exact ⟨r,⟨hr',hr.2⟩,he'⟩
  choose t ht he' using hreach
  have hti a i := Ioc_subset_Icc_self (ht a i)
  refine ⟨t,?_,fun a => ⟨?_,fun i => ⟨ht a i,he' a i⟩⟩⟩
  · apply continuous_pi
    intro i
    rw [continuous_iff_continuousAt]
    intro a
    change Tendsto (fun z => t z i) (𝓝 a) (𝓝 (t a i))
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun z => |Z z (t a i) - x i| / m) (𝓝 a) (𝓝 0) := by
      have h := (((continuous_apply (t a i)).comp hc).tendsto a).sub_const (x i)
      simpa [Function.comp_def,he'] using h.abs.div_const m
    apply squeeze_zero (fun _ => dist_nonneg) _ hlim
    intro z
    rw [Real.dist_eq,le_div_iff₀ hm,mul_comm]
    rcases le_total (t a i) (t z i) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm]
      have hl := (hZ z).lower (hv z) (hti a i) (hti z i) h
      rw [he' z i] at hl
      exact hl.trans (le_abs_self _)
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      have hl := (hZ z).lower (hv z) (hti z i) (hti a i) h
      rw [he' z i] at hl
      exact hl.trans (le_abs_self _)
  · intro i j hij
    apply ((hmono a).lt_iff_lt (hti a i) (hti a j)).mp
    rw [he',he']
    exact hxi hij

/-- Construction of (5.2) from a family of smoothed speed fields.
Use p = χ(5b/4), q = χ(3b/2) and x i = (i+1)/N. -/
theorem marker_launch {p q l U : ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hT : 0 ≤ T) (hp : 0 < p) (hpq : p < q) (hl : 0 < l)
    (hs : (max q U - min p l)*T < 1/2)
    (hx : ∀ i, x i ∈ Ioc 0 (min p l*T)) (hxi : StrictMono x)
    (hM : ∀ a x, Measurable fun r => V a r x)
    (hL : ∀ a r, r ∈ Icc 0 T → LipschitzWith K (V a r))
    (hB : ∀ a r, r ∈ Icc 0 T → ∀ y, V a r y ∈ Icc l U)
    (he : ∀ a z, IntegrableOn (e a z) (Icc 0 T))
    (hd : ∀ a z, ∀ᵐ r ∂volume.restrict (Icc 0 T), ∀ y, |V a r y - V z r y| ≤ |e a z r|)
    (hm : ∀ a, Tendsto (fun z => ∫ r in Icc 0 T, |e a z r|) (𝓝 a) (𝓝 0)) :
    ∃ (Y₀ : A → ℝ → ℝ) (t : A → Fin n → ℝ) (Y : A → Fin n → ℝ → ℝ),
      Continuous Y₀ ∧ Continuous t ∧ Continuous Y ∧ Continuous (fun a i => -Y a i 0) ∧
      ∀ a, MarkerFlow T (fun r y => min p (V a r y)) (Y₀ a) ∧ Y₀ a 0 = 0 ∧
        StrictMono (t a) ∧ StrictMono (fun i => -Y a i 0) ∧
        ∀ i, t a i ∈ Ioc 0 T ∧ Y₀ a (t a i) = x i ∧
          MarkerFlow T (fun r y => max q (V a r y)) (Y a i) ∧ Y a i (t a i) = x i ∧
          -Y a i 0 ∈ Ioo (0:ℝ) (1/2) ∧
          (q-p)*t a i ≤ -Y a i 0 ∧ -Y a i 0 ≤ (max q U-min p l)*t a i := by
  have hmin := lt_min hp hl
  have h₁ (a r) (hr : r ∈ Icc 0 T) (y) : min p l ≤ min p (V a r y) :=
    min_le_min le_rfl (hB a r hr y).1
  obtain ⟨Y₀,hY₀,hmain⟩ := marker_family (V := fun a r y => min p (V a r y)) (B := p)
    (u := fun _ => 0) (b := fun _ => 0) hT (fun a y => measurable_const.min (hM a y))
    (fun a r hr => (hL a r hr).const_min p) (fun a r hr y => by
      rw [abs_of_pos (hmin.trans_le (h₁ a r hr y))]
      exact min_le_left _ _) he (by
      intro a z
      filter_upwards [hd a z] with r hr y
      exact (abs_min_sub_min_le_max _ _ _ _).trans
        (max_le (by simp [abs_nonneg]) (hr y))) hm continuous_const
    (fun _ => left_mem_Icc.mpr hT) continuous_const
  obtain ⟨t,ht,ht'⟩ := marker_hit hT hmin (fun a => (hmain a).1) hY₀ h₁
    (fun a => (hmain a).2) hx hxi
  have htr (i : Fin n) := marker_family (V := fun a r y => max q (V a r y))
    (B := max q U) (u := fun a => t a i) (b := fun _ => x i) hT
    (fun a y => measurable_const.max (hM a y)) (fun a r hr => (hL a r hr).const_max q)
    (fun a r hr y => by
      rw [abs_of_pos ((hp.trans hpq).trans_le (le_max_left _ _))]
      exact max_le_max le_rfl (hB a r hr y).2) he (by
      intro a z
      filter_upwards [hd a z] with r hr y
      exact (abs_max_sub_max_le_max _ _ _ _).trans
        (max_le (by simp [abs_nonneg]) (hr y))) hm ((continuous_apply i).comp ht)
    (fun a => Ioc_subset_Icc_self ((ht' a).2 i).1) continuous_const
  choose W hw hw' using htr
  let Y := fun a i => W i a
  have hY : Continuous Y := continuous_pi hw
  obtain ⟨hz,hz'⟩ := marker_update_clipped (K := fun _ => K) hY hpq hs
    (fun a i => ((ht' a).2 i).1) (fun a => (ht' a).1)
    (fun a => (hmain a).2) (fun a i => (hw' i a).2.trans ((ht' a).2 i).2.symm)
    hL hB (fun a => (hmain a).1) (fun a i => (hw' i a).1)
  exact ⟨Y₀,t,Y,hY₀,ht,hY,hz,fun a => ⟨(hmain a).1,(hmain a).2,(ht' a).1,(hz' a).1,
    fun i => ⟨((ht' a).2 i).1,((ht' a).2 i).2,(hw' i a).1,(hw' i a).2,(hz' a).2 i⟩⟩⟩

end Glass
