import Paper.Sections.DLeafCost
import Paper.Sections.WeightedTube

/-! §9.3. Compare the mass-weighted principal envelopes with translated
tubes, counted with the density of the whole right family. -/
noncomputable section
open MeasureTheory Set Function Real Filter
namespace Glass

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H V w t : ℝ}
    {j : SpeedBand} {φ : ℝ → ℝ}

theorem d_leaf_sum_tube (d : TrialBand κ .d H) (G : TrialBand ι j H)
    (S : Finset κ) (hw : w ∈ Ioc (0:ℝ) (1/16)) (ht : t ∈ Icc 0 H)
    (hφ : IsLeafKernel φ) (hf : ∀ i, d.φ i = leafShape φ (w^5))
    (hi : Integrable (fun x => bandDensity d.X d.m d.φ t x *
      (∫ y in Ioc (x-w) (x+w), bandDensity G.X G.m G.φ t y))) :
    (∑ i ∈ S, d.m i t * (∫ y in Icc (d.X i t-w^5) (d.X i t+w^5),
      bandDensity G.X G.m G.φ t y)) ≤
    ∫ x, bandDensity d.X d.m d.φ t x *
      (∫ y in Ioc (x-w) (x+w), bandDensity G.X G.m G.φ t y) := by
  let A := fun i => ∫ y in Icc (d.X i t-w^5) (d.X i t+w^5), bandDensity G.X G.m G.φ t y
  let B := fun x => ∫ y in Ioc (x-w) (x+w), bandDensity G.X G.m G.φ t y
  have hB (x) : 0 ≤ B x := integral_nonneg (G.density_nonneg t ht)
  have he : (∑ i ∈ S, d.m i t * A i) =
      ∫ x, ∑ i ∈ S, d.labelDensity t x i * A i := by
    rw [integral_finsetSum _ fun i _ => (d.label_spec ht i).2.2.mul_const _]
    simp_rw [integral_mul_const,d.label_mass]
  rw [he]
  apply integral_mono (integrable_finsetSum _ fun i _ => (d.label_spec ht i).2.2.mul_const _) hi
  intro x
  change _ ≤ (∑ i, d.labelDensity t x i) * B x
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => mul_nonneg (d.density_pos ht x i) (hB x)))
  intro i _
  by_cases hz : d.labelDensity t x i = 0
  · simp [hz]
  have hnear : |x-d.X i t| < w^5 := by
    by_contra! h
    exact hz (by rw [TrialBand.labelDensity,hf,leafShape_zero hφ (pow_pos hw.1 _) h,mul_zero])
  have hpow : w^5 ≤ w*(1/16)^4 := by
    rw [show w^5 = w*w^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1.le hw.2 4) hw.1.le
  have hsub : Icc (d.X i t-w^5) (d.X i t+w^5) ⊆ Ioc (x-w) (x+w) := by
    intro y hy
    constructor <;> linarith only [abs_lt.mp hnear,hpow,hw.1,hy.1,hy.2]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (G.density_total ht).1.integrableOn
    (Eventually.of_forall (G.density_nonneg t ht)) hsub.eventuallySubset) (d.density_pos ht x i)

theorem d_leaf_sum_majorant (a : TrialBand ι .a H) (d : TrialBand κ .d H)
    (k : TrialBand ν .k H) (S : Finset κ) (hH : 0 ≤ H) (hV : 0 ≤ V)
    (hw : w ∈ Ioc (0:ℝ) (1/16)) (hφ : IsLeafKernel φ)
    (hf : ∀ i, d.φ i = leafShape φ (w^5)) (hb : TrialBand.BandBounds a d k V) :
    ∃ E : ℝ → ℝ, IntegrableOn E (Icc 0 H) ∧
      (∫ t in (0:ℝ)..H, E t) ≤ (2*H+32)*(w*V + w*V^2) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 H),
        (∑ i ∈ S, (w*d.m i t + d.m i t *
          (∫ x in Icc (d.X i t - w^5) (d.X i t + w^5),
            bandDensity a.X a.m a.φ t x + bandDensity k.X k.m k.φ t x))) ≤ E t := by
  let A := fun t x => bandDensity d.X d.m d.φ t x *
    (∫ y in Ioc (x-w) (x+w), bandDensity a.X a.m a.φ t y)
  let K := fun t x => bandDensity d.X d.m d.φ t x *
    (∫ y in Ioc (x-w) (x+w), bandDensity k.X k.m k.φ t y)
  obtain ⟨ha,ha'⟩ := d.weighted_tube_interval a (by intro h; cases h) hH hw.1.le hb.td hb.ta
  obtain ⟨hk,hk'⟩ := d.weighted_tube_interval k (by intro h; cases h) hH hw.1.le hb.td hb.tk
  have hai : IntegrableOn (fun t => ∫ x, A t x) (Icc 0 H) := ha.integral_prod_left
  have hki : IntegrableOn (fun t => ∫ x, K t x) (Icc 0 H) := hk.integral_prod_left
  let E := fun t => w*(2*V) + ((∫ x, A t x) + ∫ x, K t x)
  refine ⟨E,(integrable_const _).add (hai.add hki),?_,?_⟩
  · rw [intervalIntegral.integral_of_le hH,← integral_Icc_eq_integral_Ioc] at ha' hk' ⊢
    unfold E
    rw [integral_add (g := fun t => (∫ x, A t x) + ∫ x, K t x) (integrable_const _) (hai.add hki),integral_add hai hki,
      setIntegral_const,Real.volume_real_Icc_of_le hH,smul_eq_mul,sub_zero]
    have hpos := hw.1
    refine (add_le_add_right (add_le_add ha' hk') _).trans ?_
    linarith only [show 0 ≤ 32*w*V from by positivity,show 0 ≤ 2*H*w*V^2 from by positivity]
  filter_upwards [ha.prod_right_ae,hk.prod_right_ae,ae_restrict_mem measurableSet_Icc] with t hua huk ht
  have hma := d_leaf_sum_tube d a S hw ht hφ hf hua
  have hmk := d_leaf_sum_tube d k S hw ht hφ hf huk
  have hm : (∑ i ∈ S, d.m i t) ≤ 2*V := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => d.pos i t ht)).trans ?_
    have hs := (d.label_total ht).trans ((d.before_total ht).trans hb.td)
    simpa only [d.label_mass] using hs
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left hm hw.1.le) ?_
  refine le_trans ?_ (add_le_add hma hmk)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [integral_add (a.density_total ht).1.integrableOn (k.density_total ht).1.integrableOn,mul_add]

end Glass
