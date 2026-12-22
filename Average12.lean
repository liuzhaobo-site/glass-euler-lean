import Marker12
import Mathlib.MeasureTheory.Integral.Prod

/-! §5, the one-sided moving average in (5.5). Bounds on each spatial
slice need only hold almost everywhere, so jump representatives at a shock
do not affect any of the statements. -/
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology
namespace Glass.Average12

def mean (ν : ℝ) (c : ℝ → ℝ) (y : ℝ) := (∫ x in (y-ν)..y, c x)/ν

variable {ν B q U : ℝ} {c d : ℝ → ℝ}

private theorem interval_int (hc : Measurable c) (hb : ∀ᵐ x, |c x| ≤ B) (s t : ℝ) :
    IntervalIntegrable c volume s t := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (C := B) (by simp [uIoc])).mono'
    hc.aestronglyMeasurable (ae_restrict_of_ae (hb.mono fun _ h => by
      rwa [Real.norm_eq_abs]))

private theorem integral_bound (hb : ∀ᵐ x, |c x| ≤ B) (s t : ℝ) :
    |∫ x in s..t, c x| ≤ B*|t-s| := by
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [hb] with x hx _
  rwa [Real.norm_eq_abs]

theorem mean_bound (hν : 0 < ν) (hb : ∀ᵐ x, |c x| ≤ B) (y : ℝ) :
    |mean ν c y| ≤ B := by
  rw [mean,abs_div,abs_of_pos hν,div_le_iff₀ hν]
  simpa only [sub_sub_cancel,abs_of_pos hν] using integral_bound hb (y-ν) y

theorem mean_lipschitz (hν : 0 < ν) (hc : Measurable c) (hb : ∀ᵐ x, |c x| ≤ B) :
    LipschitzWith (Real.toNNReal (2*B/ν)) (mean ν c) := by
  have hi := interval_int hc hb
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  rw [Real.dist_eq,Real.dist_eq,mean,mean,← sub_div,
    intervalIntegral.integral_interval_sub_interval_comm' (hi _ _) (hi _ _) (hi _ _),
    abs_div,abs_of_pos hν]
  have hl := integral_bound hb (t-ν) (s-ν)
  rw [sub_sub_sub_cancel_right] at hl
  exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add (integral_bound hb t s) hl)) hν.le).trans_eq (by ring)

/-- Between two fields only their difference needs to be integrable
on the full line. Nonzero common background speeds are allowed. -/
theorem mean_difference (hν : 0 < ν) (hc : Measurable c) (hd : Measurable d)
    (hb : ∀ᵐ x, |c x| ≤ B) (hb' : ∀ᵐ x, |d x| ≤ B)
    (hi : Integrable (fun x => |c x - d x|)) (y : ℝ) :
    |mean ν c y - mean ν d y| ≤ (∫ x, |c x - d x|)/ν := by
  have hy := sub_le_self y hν.le
  rw [mean,mean,← sub_div,← intervalIntegral.integral_sub
    (interval_int hc hb _ _) (interval_int hd hb' _ _),abs_div,abs_of_pos hν]
  refine div_le_div_of_nonneg_right ((intervalIntegral.abs_integral_le_integral_abs hy).trans ?_) hν.le
  rw [intervalIntegral.integral_of_le hy]
  exact setIntegral_le_integral hi (Eventually.of_forall fun _ => abs_nonneg _)

/-- A left window needs a left margin ν beyond the admissible marker
strip. The open sound-speed band excludes the actual shock location. -/
theorem mean_strip (hν : 0 < ν) (hc : Measurable c) (hb : ∀ᵐ x, |c x| ≤ B)
    {X y : ℝ} (hy : X-y ∈ Icc 0 (1/4))
    (hs : ∀ᵐ x, X-x ∈ Ioo 0 (1/4+ν) → c x ∈ Icc q U) :
    mean ν c y ∈ Icc q U := by
  have h : ∀ᵐ x ∂volume.restrict (Icc (y-ν) y), c x ∈ Icc q U := by
    filter_upwards [ae_restrict_of_ae hs,ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) y),
      ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) (y-ν))] with x hx ht hr hl
    exact hx ⟨by linarith only [hy.1,lt_of_le_of_ne ht.2 hr],
      by linarith only [hy.2,lt_of_le_of_ne ht.1 hl.symm]⟩
  have hle := sub_le_self y hν.le
  have hi := interval_int hc hb (y-ν) y
  have ha := intervalIntegral.integral_mono_ae_restrict hle
    (intervalIntegrable_const (c := q)) hi (h.mono fun _ h' => h'.1)
  have hu := intervalIntegral.integral_mono_ae_restrict hle hi
    (intervalIntegrable_const (c := U)) (h.mono fun _ h' => h'.2)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel,mul_comm] at ha hu
  exact ⟨(le_div_iff₀ hν).mpr ha,(div_le_iff₀ hν).mpr hu⟩

variable {A : Type*} [TopologicalSpace A] {T : ℝ} {C : A → ℝ → ℝ → ℝ}

def field (ν : ℝ) (C : A → ℝ → ℝ → ℝ) (a : A) (t : ℝ) := mean ν (C a t)
def discrepancy (C : A → ℝ → ℝ → ℝ) (a z : A) (p : ℝ × ℝ) :=
  |C a p.1 p.2 - C z p.1 p.2|
def error (ν : ℝ) (C : A → ℝ → ℝ → ℝ) (a z : A) (t : ℝ) :=
  (∫ x, |C a t x - C z t x|)/ν
abbrev spacetime (T : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc (0:ℝ) T)).prod volume

omit [TopologicalSpace A] in
theorem measurable_field (hν : 0 < ν) (hm : ∀ a, Measurable (Function.uncurry (C a)))
    (a : A) (y : ℝ) : Measurable fun t => field ν C a t y := by
  simp only [field,mean,intervalIntegral.integral_of_le (sub_le_self y hν.le)]
  exact ((hm a).stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Ioc (y-ν) y))).measurable.div_const ν

omit [TopologicalSpace A] in
private theorem measurable_slice (hm : ∀ a, Measurable (Function.uncurry (C a)))
    (a : A) (t : ℝ) : Measurable (C a t) :=
  (hm a).comp (measurable_const.prodMk measurable_id)

omit [TopologicalSpace A] in
theorem error_formula (hν : 0 < ν) {a z : A}
    (hi : Integrable (discrepancy C a z) (spacetime T)) :
    IntegrableOn (error ν C a z) (Icc 0 T) ∧
    (∫ t in Icc 0 T, |error ν C a z t|) = (∫ p, discrepancy C a z p ∂spacetime T)/ν := by
  refine ⟨hi.integral_prod_left.div_const ν,?_⟩
  have hn (t : ℝ) : 0 ≤ error ν C a z t :=
    div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) hν.le
  simp_rw [abs_of_nonneg (hn _)]
  unfold error
  rw [integral_div,integral_prod _ hi]
  rfl

omit [TopologicalSpace A] in
theorem field_error (hν : 0 < ν)
    (hm : ∀ a, Measurable (Function.uncurry (C a)))
    (hb : ∀ a t, t ∈ Icc 0 T → ∀ᵐ x, |C a t x| ≤ B)
    {a z : A} (hi : Integrable (discrepancy C a z) (spacetime T)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ y,
      |field ν C a t y - field ν C z t y| ≤ |error ν C a z t| := by
  filter_upwards [hi.prod_right_ae,ae_restrict_mem measurableSet_Icc] with t ht ht' y
  exact (mean_difference hν (measurable_slice hm a t) (measurable_slice hm z t)
    (hb a t ht') (hb z t ht') ht y).trans (le_abs_self _)

/-- Continuity for one fixed positive width; no uniformity in ν is claimed. -/
theorem error_tendsto (hν : 0 < ν)
    (hi : ∀ a z, Integrable (discrepancy C a z) (spacetime T))
    (ht : ∀ a, Tendsto (fun z => ∫ p, discrepancy C a z p ∂spacetime T) (𝓝 a) (𝓝 0))
    (a : A) :
    Tendsto (fun z => ∫ t in Icc 0 T, |error ν C a z t|) (𝓝 a) (𝓝 0) := by
  simp_rw [(error_formula hν (hi a _)).2]
  simpa only [zero_div] using (ht a).div_const ν

variable {n : ℕ} {l p : ℝ} {X : A → ℝ → ℝ} {x : Fin n → ℝ}

/-- (5.5)–(5.6) from the unaveraged sound speed. The hypotheses about
the time-space L¹ distance concern differences only. Spatial bounds
are essential bounds on each slice; no joint continuity is imposed. -/
theorem average_launch (hν : 0 < ν) (hT : 0 ≤ T) (hl : 0 < l) (hlp : l ≤ p)
    (hpq : p < q) (hqu : q ≤ U) (hsmall : (U-l)*T < 1/4)
    (hX : ∀ a, Marker12.Speed T l p (X a)) (h0 : ∀ a, X a 0 = 0)
    (hc : Continuous X) (hx : ∀ i, x i ∈ Ioc 0 (l*T)) (hxi : StrictMono x)
    (hm : ∀ a, Measurable (Function.uncurry (C a)))
    (hb : ∀ a t, t ∈ Icc 0 T → ∀ᵐ u, |C a t u| ≤ B)
    (hi : ∀ a z, Integrable (discrepancy C a z) (spacetime T))
    (ht : ∀ a, Tendsto (fun z => ∫ w, discrepancy C a z w ∂spacetime T) (𝓝 a) (𝓝 0))
    (hs : ∀ a t, t ∈ Icc 0 T → ∀ᵐ u, X a t - u ∈ Ioo 0 (1/4+ν) → C a t u ∈ Icc q U) :
    ∃ (s : A → Fin n → ℝ) (Y : A → Fin n → ℝ → ℝ),
      Continuous s ∧ Continuous Y ∧ Continuous (fun a i => -Y a i 0) ∧
      ∀ a, StrictMono (s a) ∧ StrictMono (fun i => -Y a i 0) ∧
        (∀ i j, i < j → ∀ t ∈ Icc 0 (s a i), Y a j t < Y a i t) ∧
        ∀ i, s a i ∈ Ioc 0 T ∧ X a (s a i) = x i ∧
          MarkerFlow T (field ν C a) (Y a i) ∧ Y a i (s a i) = x i ∧
          -Y a i 0 ∈ Ioo (0:ℝ) (1/4) ∧
          ∀ t ∈ Icc 0 (s a i), (q-p)*(s a i-t) ≤ X a t-Y a i t ∧
            X a t-Y a i t ≤ (U-l)*(s a i-t) ∧ X a t-Y a i t < 1/4 := by
  exact Marker12.marker_launch_local (V := field ν C) (e := error ν C)
    (K := Real.toNNReal (2*B/ν)) (B := B)
    hT hl hlp hpq hqu hsmall hX h0 hc hx hxi (measurable_field hν hm)
    (fun a t h => mean_lipschitz hν (measurable_slice hm a t) (hb a t h))
    (fun a t h => mean_bound hν (hb a t h))
    (fun a z => (error_formula hν (hi a z)).1)
    (fun a z => field_error hν hm hb (hi a z)) (error_tendsto hν hi ht)
    (fun a t h _ hy => mean_strip hν (measurable_slice hm a t) (hb a t h) hy (hs a t h))

end Glass.Average12
