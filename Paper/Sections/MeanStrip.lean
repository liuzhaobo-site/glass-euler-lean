import Paper.Sections.Evolution
import Paper.Sections.ChainTime

/-! Joint continuity of the interior average and integrability of its entropy rate. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace Glass

variable {γ L T h : ℝ} {U : Path}

theorem rightMean_strip_continuous (hh : 0 < h) (hl : h < L) (hc : TimeContinuous L T U) :
    ContinuousOn (fun z => rightMean h (U z.1) z.2) (strip (L-h) T) := by
  intro z hz
  have ht : z.1 ∈ Icc 0 T := Ioo_subset_Icc_self hz.1
  have hm : MapsTo Prod.fst (strip (L-h) T) (Icc 0 T) :=
    fun _ hw => Ioo_subset_Icc_self hw.1
  have hn : MapsTo Prod.snd (strip (L-h) T) (Icc 0 (L-h)) :=
    fun _ hw => Ioo_subset_Icc_self hw.2
  have hspace := (rightMean_ac hh.le hl.le (hc z.1 ht).1).continuousOn
  rw [uIcc_of_le (sub_nonneg.mpr hl.le)] at hspace
  have hx := (hspace.comp continuousOn_snd hn) z hz
  have htime := (hc z.1 ht).2.comp
    (continuous_fst.continuousWithinAt.tendsto_nhdsWithin (x := z) hm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun w : ℝ × ℝ => h⁻¹ * l1 L (U w.1) (U z.1) +
      ‖rightMean h (U z.1) w.2 - rightMean h (U z.1) z.2‖) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw
    rw [← dist_eq_norm, ← dist_eq_norm]
    apply (dist_triangle _ (rightMean h (U z.1) w.2) _).trans
    rw [dist_eq_norm]
    exact add_le_add_left (rightMean_l1 hh hw.2 (hc w.1 (hm hw)).1 (hc z.1 ht).1) _
  · simpa only [mul_zero, zero_add, Function.comp_apply] using
      (htime.const_mul h⁻¹).add (tendsto_iff_norm_sub_tendsto_zero.mp hx)

theorem meanStrip_integrable (hg : 1 < γ) (_hT : 0 < T)
    (hh : 0 < h) (hl : h < L) (hu : Admissible γ L T U) (hc : TimeContinuous L T U)
    {K : Set State} (hK : IsCompact K) (hphys : K ⊆ {u | Physical γ u})
    (hval : ∀ t ∈ Icc 0 T, ∀ x ∈ Ioo 0 (L-h), rightMean h (U t) x ∈ K)
    {ψ : ℝ → ℝ} (hp : Continuous ψ) :
    IntegrableOn (fun z => ψ z.2 * fderiv ℝ (entropy γ) (rightMean h (U z.1) z.2)
      (meanSlope γ h U z.1 z.2)) (strip (L-h) T) := by
  let A := fun z : ℝ × ℝ => fderiv ℝ (entropy γ) (rightMean h (U z.1) z.2)
  have hs : MeasurableSet (strip (L-h) T) := measurableSet_Ioo.prod measurableSet_Ioo
  have hm : MapsTo (fun z => rightMean h (U z.1) z.2) (strip (L-h) T) K :=
    fun z hz => hval z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2
  have hd : ContDiffOn ℝ 1 (fderiv ℝ (entropy γ)) {u | Physical γ u} :=
    (entropy_smooth hg).fderiv_of_isOpen (physical_open hg) (by decide)
  have ha : ContinuousOn A (strip (L-h) T) :=
    (hd.continuousOn.mono hphys).comp (rightMean_strip_continuous hh hl hc) hm
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hd.continuousOn.mono hphys)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := L-h)).exists_bound_of_continuousOn hp.continuousOn
  have hi := meanSlope_strip_integrable hh.le hu
  have he : Continuous (fun p : (State →L[ℝ] ℝ) × State => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hmeas : AEStronglyMeasurable (fun z => A z (meanSlope γ h U z.1 z.2))
      (volume.restrict (strip (L-h) T)) :=
    he.comp_aestronglyMeasurable ((ha.aestronglyMeasurable hs).prodMk hi.aestronglyMeasurable)
  refine ((hi.norm.const_mul M).const_mul B).mono'
    ((hp.comp continuous_snd).aestronglyMeasurable.mul hmeas) ?_
  filter_upwards [ae_restrict_mem hs] with z hz
  rw [norm_mul]
  exact mul_le_mul (hB _ (Ioo_subset_Icc_self hz.2))
    (((A z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM _ (hm hz)) (norm_nonneg _)))
    (norm_nonneg _) ((norm_nonneg _).trans (hB _ (Ioo_subset_Icc_self hz.2)))

/-- Integrate the pointwise entropy increment in space, then switch the order
of integration using the integrable spacetime rate. -/
theorem mean_entropy_time (hg : 1 < γ) (hT : 0 < T)
    (hh : 0 < h) (hl : h < L) (hu : Admissible γ L T U) (hc : TimeContinuous L T U)
    {K : Set State} (hK : IsCompact K) (hphys : K ⊆ {u | Physical γ u})
    (hval : ∀ t ∈ Icc 0 T, ∀ x ∈ Ioo 0 (L-h), rightMean h (U t) x ∈ K)
    {ψ : ℝ → ℝ} (hp : Continuous ψ)
    (ha : ∀ᵐ x ∂dx (L-h), AbsolutelyContinuousOnInterval (fun t => rightMean h (U t) x) 0 T ∧
      ∀ᵐ t ∂dx T, HasDerivAt (fun r => rightMean h (U r) x) (meanSlope γ h U t x) t) :
    (∫ x, ψ x * (entropy γ (rightMean h (U T) x) - entropy γ (rightMean h (U 0) x))
      ∂dx (L-h)) =
      (∫ t, ∫ x, ψ x * fderiv ℝ (entropy γ) (rightMean h (U t) x)
        (meanSlope γ h U t x) ∂dx (L-h) ∂dx T) ∧
    Integrable (fun t => ∫ x, ψ x * fderiv ℝ (entropy γ) (rightMean h (U t) x)
      (meanSlope γ h U t x) ∂dx (L-h)) (dx T) := by
  have hi := meanStrip_integrable hg hT hh hl hu hc hK hphys hval hp
  rw [IntegrableOn, Measure.volume_eq_prod, strip, ← Measure.prod_restrict] at hi
  refine ⟨?_, hi.integral_prod_left⟩
  unfold dx at ha ⊢
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [ha, ae_restrict_mem measurableSet_Ioo] with x hx hx'
  have he := entropy_ac_integral (v := fun t => meanSlope γ h U t x) hT hg hx.1
    (fun t ht => hphys (hval t ht x hx')) hx.2
  rw [he.2, integral_const_mul]
  rfl

end Glass
