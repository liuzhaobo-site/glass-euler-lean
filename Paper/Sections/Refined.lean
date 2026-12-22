import Paper.Sections.StationaryAmount
import Paper.Sections.Trial
import Paper.Sections.Rate

/-! §8.2, eq:refined. Keep the first family's mass in the transverse bound. -/
noncomputable section
open MeasureTheory Set Real
namespace Glass.TrialBand

variable {ι κ δ : Type} [Fintype ι] [Fintype κ] [Fintype δ]
  {i j w : SpeedBand} {H V C K : ℝ} (F : TrialBand ι i H) (G : TrialBand κ j H)

def overlap (t : ℝ) := ∫ x, bandDensity F.X F.m F.φ t x * bandDensity G.X G.m G.φ t x

theorem overlap_integrable : IntegrableOn (F.overlap G) (Icc 0 H) := by
  let S := ⋃ l, (fun z : ℝ × ℝ => z.1 + z.2) ''
    ((F.X l '' Icc 0 H) ×ˢ tsupport (F.φ l))
  have hs : IsCompact S := isCompact_iUnion fun l =>
    ((isCompact_Icc.image_of_continuousOn (F.lip l).continuousOn).prod
      (F.compact l)).image (continuous_fst.add continuous_snd)
  let f := fun t x => bandDensity F.X F.m F.φ t x * bandDensity G.X G.m G.φ t x
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Icc 0 H)).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict, ← IntegrableOn]
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod hs)
    exact ((bandDensity_continuous (fun l => (F.lip l).continuousOn) F.cont F.shape).mul
      (bandDensity_continuous (fun l => (G.lip l).continuousOn) G.cont G.shape)).mono
      (fun _ h => ⟨h.1, mem_univ _⟩)
  refine hi.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  apply setIntegral_eq_integral_of_forall_compl_eq_zero (f := f t)
  intro x hx
  have hz (l : ι) : F.φ l (x - F.X l t) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hx (mem_iUnion.mpr ⟨l, (F.X l t, x - F.X l t),
      ⟨mem_image_of_mem _ ht, h⟩, add_sub_cancel _ _⟩)
  simp only [f, bandDensity, hz, mul_zero, Finset.sum_const_zero, zero_mul]

theorem cross_linear (hne : i ≠ j) (hH : 0 ≤ H) (hg : G.total H ≤ 2*V) :
    F.cross G H ≤ 4*V*F.total H := by
  have ht : H ∈ Icc 0 H := right_mem_Icc.mpr hH
  have h : F.cross G H ≤ F.total H * (G.total H / (1/2)) :=
    interaction_bound (M := fun l => runningMass (F.m l) H)
      (P := fun l => runningMass (G.m l) H) hH (by norm_num : (0:ℝ) < 1/2)
      (fun l => (F.lip l).continuousOn) (fun l => (G.lip l).continuousOn) F.cont G.cont
      (fun l => (F.running ht l).1) (fun l => (G.running ht l).1)
      (fun l => (F.running ht l).2)
      (fun l s hs => ⟨G.pos l s hs, (G.running ht l).2 s hs⟩)
      F.shape F.compact F.nonneg F.prob G.shape G.nonneg G.prob
      (fun l r => gap_of_bands hne (F.lip l) (G.lip r) (F.speed l) (G.speed r))
  refine h.trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right hg (F.nonneg_total ht)]

theorem principal_total (hH : 0 ≤ H) {R : ι → ℝ → ℝ} (he : exp (8*C*V) ≤ 2)
    (hm : ∀ l, AbsolutelyContinuousOnInterval (F.m l) 0 H)
    (hr : ∀ l, IntegrableOn (R l) (Icc 0 H) ∧ (∫ t in Icc 0 H, |R l t|) ≤ 8*C*V)
    (hd : ∀ l, ∀ᵐ t ∂volume.restrict (Icc 0 H), deriv (F.m l) t ≤ R l t * F.m l t) :
    F.total H ≤ 2 * ∑ l, F.m l 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  obtain ⟨s, hs, hmax, _⟩ := runningMass_attains (F.cont l) (right_mem_Icc.mpr hH)
  rw [hmax]
  have h₀ := F.pos l 0 (left_mem_Icc.mpr hH)
  have hms : AbsolutelyContinuousOnInterval (F.m l) 0 s := (hm l).mono (by
    rw [uIcc_of_le hs.1, uIcc_of_le hH]
    exact Icc_subset_Icc_right hs.2)
  exact ((mass_factors_of_rate le_rfl hs.1 hs.2 (hr l)).2 _ hms h₀).1
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) (hd l))
    |>.trans (mul_le_mul_of_nonneg_right he h₀)

theorem born_total (hH : 0 ≤ H) {R B : ι → ℝ → ℝ} (he : exp K ≤ 2)
    (hm : ∀ l, StationaryBalance K H (F.m l) (R l) (B l)) (hz : ∀ l, F.m l 0 = 0) :
    F.total H ≤ 2 * ∫ t in Icc 0 H, ∑ l, B l t := by
  have hi (l : ι) := (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mp (hm l).births
  rw [integral_finsetSum _ (fun l _ => hi l), Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  obtain ⟨s, hs, hmax, _⟩ := runningMass_attains (F.cont l) (right_mem_Icc.mpr hH)
  rw [hmax]
  have sub : Icc 0 s ⊆ Icc 0 H := Icc_subset_Icc_right hs.2
  have h := hm l
  have hms : AbsolutelyContinuousOnInterval (F.m l) 0 s := h.mass.mono (by
    rw [uIcc_of_le hs.1, uIcc_of_le hH]
    exact sub)
  have hr := (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mp h.rate
  have hu := (birth_factor hs.1 hms h.start
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hr.mono_set sub))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr ((hi l).mono_set sub))
    (ae_restrict_of_ae_restrict_of_subset sub h.sign)
    (ae_restrict_of_ae_restrict_of_subset sub h.ode)
    ((intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Filter.Eventually.of_forall fun t => abs_nonneg (R l t)) h.rate.abs).trans h.bound)).2
  rw [hz, zero_add, intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc] at hu
  exact hu.trans ((mul_le_mul_of_nonneg_left (setIntegral_mono_set (hi l) h.sign
    (Filter.Eventually.of_forall fun _ ht => sub ht)) (exp_pos K).le).trans
      (mul_le_mul_of_nonneg_right he (integral_nonneg_of_ae h.sign)))

/-- In particular the stationary total controls the spatial integral at exit. -/
theorem density_total {t : ℝ} (ht : t ∈ Icc 0 H) :
    Integrable (bandDensity F.X F.m F.φ t) ∧
    (∫ x, bandDensity F.X F.m F.φ t x) ≤ F.total H := by
  have hprob (l : ι) : (∫ x, F.φ l (x - F.X l t)) = 1 := by
    rw [integral_sub_right_eq_self, F.prob]
  have hi (l : ι) (_ : l ∈ Finset.univ) :=
    (integrable_of_integral_eq_one (hprob l)).const_mul (F.m l t)
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold bandDensity
  rw [integral_finsetSum _ hi]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [integral_const_mul, hprob, mul_one]
  exact (F.running (right_mem_Icc.mpr (ht.1.trans ht.2)) l).2 t ht

/-- The source and charge assumptions are a.e. estimates on the sums of
the instantaneous rates. Only the opposite family needs a trial mass cap. -/
theorem refined {α : Type} [Fintype α]
    (a : TrialBand ι i H) (k : TrialBand κ j H) (d : TrialBand δ w H)
    (had : i ≠ w) (hkd : j ≠ w) (hH : 0 ≤ H) (hV : 0 ≤ V) (hC : 0 ≤ C)
    (hd : d.total H ≤ 2*V) (ha : a.total H ≤ 2 * ∑ l, a.m l 0)
    {R B : κ → ℝ → ℝ} (he : exp K ≤ 2)
    (hm : ∀ l, StationaryBalance K H (k.m l) (R l) (B l)) (hz : ∀ l, k.m l 0 = 0)
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 H), (∑ l, B l t) ≤ C*V^2 * a.overlap d t)
    {charge : α → ℝ → ℝ}
    (hi : ∀ l, AEStronglyMeasurable (charge l) (volume.restrict (Icc 0 H)))
    (hq : ∀ᵐ t ∂volume.restrict (Icc 0 H), (∑ l, |charge l t|) ≤ C * k.overlap d t) :
    k.total H ≤ 16*C*V^3 * ∑ l, a.m l 0 ∧
      (∑ l, ∫ t in Icc 0 H, |charge l t|) ≤ 4*C*V*k.total H := by
  constructor
  · have hiB : IntegrableOn (fun t => ∑ l, B l t) (Icc 0 H) :=
      integrable_finsetSum _ (fun l _ =>
        (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mp (hm l).births)
    have hint := integral_mono_ae hiB ((a.overlap_integrable d).const_mul (C*V^2)) hb
    rw [integral_const_mul] at hint
    have hac := (a.cross_linear d had hH hd).trans
      (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4*V))
    refine (k.born_total hH he hm hz).trans ?_
    exact (mul_le_mul_of_nonneg_left (hint.trans
      (mul_le_mul_of_nonneg_left hac (by positivity : 0 ≤ C*V^2))) (by norm_num : (0:ℝ) ≤ 2))
      |>.trans_eq (by ring)
  · have hub := (k.overlap_integrable d).const_mul C
    have hi' (l : α) : IntegrableOn (fun t => |charge l t|) (Icc 0 H) := by
      apply Integrable.abs
      apply hub.mono' (hi l)
      filter_upwards [hq] with t ht
      rw [Real.norm_eq_abs]
      exact (Finset.single_le_sum (f := fun r => |charge r t|)
        (fun r _ => abs_nonneg _) (Finset.mem_univ l)).trans ht
    rw [← integral_finsetSum _ (fun l _ => hi' l)]
    have hint := integral_mono_ae (integrable_finsetSum _ (fun l _ => hi' l)) hub hq
    rw [integral_const_mul] at hint
    exact (hint.trans (mul_le_mul_of_nonneg_left (k.cross_linear d hkd hH hd) hC))
      |>.trans_eq (by ring)

end Glass.TrialBand
