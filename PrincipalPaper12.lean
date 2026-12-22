import Signed12

/-! A sharper principal term in (9.10). The interval centred at a
principal d wave has length 2ω⁵ throughout. The transverse estimate
uses translates of that wave, so the constant is independent of how
many principal waves are selected. -/
noncomputable section
open Set Real MeasureTheory Filter
namespace Glass.Reverse12.Weighted

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {H V w : ℝ} (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)

def principalCross (w : ℝ) (i : κ) (t : ℝ) :=
  ∫ x in Icc (d.X i t - w^5) (d.X i t + w^5),
    bandDensity a.X a.m a.φ t x + bandDensity k.X k.m k.φ t x

omit [Fintype κ] in
theorem principalCross_bound (hh : 0 ≤ H) (hw : 0 ≤ w)
    (ha : a.total H ≤ 2*V) (hk : k.total H ≤ 2*V) (i : κ) :
    IntegrableOn (principalCross a d k w i) (Icc 0 H) ∧
      (∫ t in Icc 0 H, principalCross a d k w i t) ≤ 16*w^5*V := by
  let Y := fun t => d.X i t - w^5
  let q := fun t x => bandDensity a.X a.m a.φ t x + bandDensity k.X k.m k.φ t x
  have hy : ContinuousOn Y (Icc 0 H) := (d.lip i).continuousOn.sub continuousOn_const
  have hq : ContinuousOn (Function.uncurry q) (Icc 0 H ×ˢ univ) :=
    a.density_continuous.add k.density_continuous
  have htr (z : ℝ) (_ : z ∈ Icc 0 (2*w^5)) :
      (∫ t in Icc 0 H, q t (Y t + z)) ≤ 8*V := by
    simp only [Y,show ∀ t, d.X i t - w^5 + z = d.X i t + (z-w^5) by intro t; ring]
    exact a.translate_pair k (i := .d) (fun h => nomatch h) (fun h => nomatch h) hh
      (d.lip i) (d.speed i) ha hk _
  have hr : 0 ≤ 2*w^5 := by positivity
  obtain ⟨hi,hu⟩ := gap_rectangle le_rfl hh le_rfl hr hy hq
    (fun t ht x => add_nonneg (a.density_nonneg t ht x) (k.density_nonneg t ht x)) htr
  have he (t : ℝ) : (∫ z in Icc 0 (2*w^5), q t (Y t + z)) = principalCross a d k w i t := by
    have ht : Y t ≤ d.X i t + w^5 := by unfold Y; linarith
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hr,
      intervalIntegral.integral_comp_add_left,add_zero,
      show Y t + 2*w^5 = d.X i t + w^5 by unfold Y; ring,
      intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc]
    rfl
  simp_rw [he] at hi hu
  rw [intervalIntegral.integral_of_le hh,← integral_Icc_eq_integral_Ioc] at hu
  exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hh).mp hi,hu.trans_eq (by ring)⟩

theorem principal_sum_bound (hh : 0 ≤ H) (hw : 0 ≤ w) (hv : 0 ≤ V)
    (ha : a.total H ≤ 2*V) (hd : d.total H ≤ 2*V) (hk : k.total H ≤ 2*V) (S : Finset κ) :
    ∃ E : ℝ → ℝ, IntegrableOn E (Icc 0 H) ∧
      (∫ t in (0:ℝ)..H, E t) ≤ 4*H*w^5*V + 32*w^5*V^2 ∧
      ∀ t ∈ Icc 0 H, (∑ i ∈ S, (2*w^5*d.m i t + d.m i t *
        principalCross a d k w i t)) ≤ E t := by
  let e := fun i t => runningMass (d.m i) H * principalCross a d k w i t
  have h := principalCross_bound a d k hh hw ha hk
  have hi (i) (_ : i ∈ S) : IntegrableOn (e i) (Icc 0 H) := (h i).1.const_mul _
  have hn := d.running (right_mem_Icc.mpr hh)
  have hsum : (∑ i ∈ S, runningMass (d.m i) H) ≤ 2*V :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => (hn i).1)).trans hd
  refine ⟨fun t => 4*w^5*V + ∑ i ∈ S, e i t,
    by
      unfold IntegrableOn
      exact ((integrable_const (4*w^5*V)).add (integrable_finsetSum _ hi)).congr
        (Eventually.of_forall fun _ => rfl),?_,?_⟩
  · rw [intervalIntegral.integral_of_le hh,← integral_Icc_eq_integral_Ioc,
      integral_add (integrable_const (4*w^5*V)) (integrable_finsetSum _ hi),
      setIntegral_const,Real.volume_real_Icc_of_le hh,smul_eq_mul,sub_zero,integral_finsetSum _ hi]
    have he : (∑ i ∈ S, ∫ t in Icc 0 H, e i t) ≤ 2*V*(16*w^5*V) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ 16*w^5*V))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      unfold e
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h i).2 (hn i).1
    linarith only [he]
  intro t ht
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  refine add_le_add ((mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum fun i _ => (hn i).2 t ht).trans hsum) (by positivity : 0 ≤ 2*w^5)).trans_eq (by ring)) ?_
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((hn i).2 t ht)
    (integral_nonneg fun x => add_nonneg (a.density_nonneg t ht x) (k.density_nonneg t ht x))

end Glass.Reverse12.Weighted
