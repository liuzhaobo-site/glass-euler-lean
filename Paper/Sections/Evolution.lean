import Paper.Sections.MeanTime
import Paper.Sections.SliceFlux

/-! Temporal evolution of a right mean on the interior strip. -/
noncomputable section
open Set MeasureTheory Filter
namespace Glass

variable {γ L T h : ℝ} {U : Path}

def meanSlope (γ h : ℝ) (U : Path) (t x : ℝ) : State :=
  h⁻¹ • (flux γ (U t x) - flux γ (U t (x+h)))


theorem meanSlope_strip_integrable (hh : 0 ≤ h) (hu : Admissible γ L T U) :
    IntegrableOn (fun z => meanSlope γ h U z.1 z.2) (strip (L-h) T) := by
  have hi := flux_strip_integrable hu
  have hsub : strip (L-h) T ⊆ strip L T :=
    Set.prod_mono (Subset.refl _) (Ioo_subset_Ioo le_rfl (sub_le_self L hh))
  have hm : MapsTo (Prod.map id (fun x : ℝ => x+h)) (strip (L-h) T) (strip L T) := by
    intro z hz
    exact ⟨hz.1, add_pos_of_pos_of_nonneg hz.2.1 hh, lt_sub_iff_add_lt.mp hz.2.2⟩
  have hpres : MeasurePreserving (Prod.map id (fun x : ℝ => x+h))
      (volume : Measure (ℝ × ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (measurePreserving_add_right volume h)
  have hp := hpres.restrict_preimage
    (show MeasurableSet (strip L T) from measurableSet_Ioo.prod measurableSet_Ioo)
  have hs : IntegrableOn (fun z => flux γ (U z.1 (z.2+h))) (strip (L-h) T) := by
    exact IntegrableOn.mono_set (hp.integrable_comp_of_integrable hi) hm.subset_preimage
  exact ((hi.mono_set hsub).sub hs).smul h⁻¹

/-- The time primitive of the slope is the difference of the integrated fluxes
at both ends of the averaging interval, simultaneously for all times. -/
theorem meanSlope_primitive (hT : 0 ≤ T) (hh : 0 ≤ h) (hu : Admissible γ L T U) :
    ∀ᵐ x ∂dx (L-h), IntervalIntegrable (fun r => meanSlope γ h U r x) volume 0 T ∧
      ∀ t ∈ Icc 0 T, (∫ r in (0:ℝ)..t, meanSlope γ h U r x) =
        h⁻¹ • (fluxTime γ U 0 t x - fluxTime γ U 0 t (x+h)) := by
  have hf := flux_intervalIntegrable_ae hu hT
  have hm : MapsTo (fun x => x+h) (Ioo 0 (L-h)) (Ioo 0 L) :=
    fun _ hx => ⟨add_pos_of_pos_of_nonneg hx.1 hh, lt_sub_iff_add_lt.mp hx.2⟩
  have hf₁ := hf.filter_mono (ae_mono (Measure.restrict_mono
    (Ioo_subset_Ioo le_rfl (sub_le_self L hh)) le_rfl))
  have hf₂ := ((measurePreserving_add_right volume h).quasiMeasurePreserving.restrict hm).ae hf
  filter_upwards [hf₁,hf₂] with x hx hy
  refine ⟨(hx.sub hy).smul h⁻¹, fun t ht => ?_⟩
  have hsub := uIcc_subset_uIcc_left (show t ∈ uIcc 0 T from (uIcc_of_le hT).symm ▸ ht)
  rw [show (fun r => meanSlope γ h U r x) =
    (fun r => h⁻¹ • (flux γ (U r x) - flux γ (U r (x+h)))) from rfl,
    intervalIntegral.integral_smul, intervalIntegral.integral_sub
      (hx.mono_set hsub) (hy.mono_set hsub)]
  rfl

theorem mean_time_ac (hT : 0 < T) (hh : 0 < h)
    (hu : Admissible γ L T U) (hc : TimeContinuous L T U)
    (he : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx (L-h),
      rightMean h (U t) x - rightMean h (U 0) x =
        h⁻¹ • (fluxTime γ U 0 t x - fluxTime γ U 0 t (x+h))) :
    ∀ᵐ x ∂dx (L-h), AbsolutelyContinuousOnInterval (fun t => rightMean h (U t) x) 0 T ∧
      ∀ᵐ t ∂dx T, HasDerivAt (fun r => rightMean h (U r) x) (meanSlope γ h U t x) t := by
  let F := fun t x => rightMean h (U t) x - rightMean h (U 0) x
  let G := fun t x => ∫ r in (0:ℝ)..t, meanSlope γ h U r x
  have hp := meanSlope_primitive hT.le hh.le hu
  have hF : ∀ᵐ x ∂dx (L-h), ContinuousOn (fun t => F t x) (Icc 0 T) := by
    unfold dx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (rightMean_time_continuous hh hx hc).sub continuousOn_const
  have hsub {t : ℝ} (ht : t ∈ Icc 0 T) : uIcc 0 t ⊆ uIcc 0 T :=
    uIcc_subset_uIcc_left ((uIcc_of_le hT.le).symm ▸ ht)
  have hG : ∀ᵐ x ∂dx (L-h), ContinuousOn (fun t => G t x) (Icc 0 T) := by
    filter_upwards [hp] with x hx
    have hga : AbsolutelyContinuousOnInterval (fun t => G t x) 0 T :=
      ac_of_integral_sub_eq hT.le hx.1 (fun s hs t ht =>
        intervalIntegral.integral_interval_sub_left (hx.1.mono_set (hsub ht))
          (hx.1.mono_set (hsub hs)))
    simpa only [uIcc_of_le hT.le] using hga.continuousOn
  have hFG : ∀ᵐ x ∂dx (L-h), ∀ t ∈ Icc 0 T, F t x = G t x := by
    apply ae_all_time_eq hF hG
    intro t ht
    filter_upwards [he t ht,hp] with x hx hx' using hx.trans (hx'.2 t ht).symm
  filter_upwards [hFG,hp] with x hx hx'
  have hinc (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      rightMean h (U t) x - rightMean h (U s) x = ∫ r in s..t, meanSlope γ h U r x := by
    rw [← intervalIntegral.integral_interval_sub_left (hx'.1.mono_set (hsub ht))
      (hx'.1.mono_set (hsub hs))]
    change _ = G t x - G s x
    rw [← hx t ht, ← hx s hs]
    exact (sub_sub_sub_cancel_right _ _ _).symm
  exact ⟨ac_of_integral_sub_eq hT.le hx'.1 hinc, ae_deriv_of_integral_sub_eq hT.le hx'.1 hinc⟩

end Glass
