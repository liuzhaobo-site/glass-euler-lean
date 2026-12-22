import Paper.Sections.MeanLaw

/-! Time Lipschitz estimates for one-sided spatial averages and original interior profiles. -/
open Set MeasureTheory Filter
namespace Glass

variable {γ L T ρ h C s t : ℝ} {U : Path}

/-- Fubini with the exact increment law, including the two endpoint times. -/
theorem mean_lip (hg : 1 < γ) (hT : 0 < T) (hh : 0 < h) (hl : h < L)
    (hu : Admissible γ L T U) (hc : TimeContinuous L T U)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t)
    (hb : ∀ r ∈ Icc 0 T, (∫ x, ‖meanSlope γ h U r x‖ ∂dx (L-h)) ≤ C*ρ) :
    (∫ x, ‖rightMean h (U t) x - rightMean h (U s) x‖ ∂dx (L-h)) ≤ C*ρ*(t-s) := by
  have : IsFiniteMeasure (dx (L-h)) := by unfold dx; infer_instance
  have hi : IntegrableOn (fun z => ‖meanSlope γ h U z.1 z.2‖)
      (Ioo s t ×ˢ Ioo 0 (L-h)) :=
    IntegrableOn.mono_set (meanSlope_strip_integrable hh.le hu).norm
      (Set.prod_mono (Ioo_subset_Ioo hs.1 ht.2) (Subset.refl _))
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  have hsub {r : ℝ} (hr : r ∈ Icc 0 T) : uIcc 0 r ⊆ uIcc 0 T :=
    uIcc_subset_uIcc_left ((uIcc_of_le hT.le).symm ▸ hr)
  have hinc : ∀ᵐ x ∂dx (L-h), rightMean h (U t) x - rightMean h (U s) x =
      ∫ r in Ioo s t, meanSlope γ h U r x := by
    have h₀ := left_mem_Icc.mpr hT.le
    filter_upwards [mean_increment hg (hh.trans hl) hT hh hu hc h₀ ht ht.1,
      mean_increment hg (hh.trans hl) hT hh hu hc h₀ hs hs.1,
      meanSlope_primitive hT.le hh.le hu] with x hxt hxs hx
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst,
      ← intervalIntegral.integral_interval_sub_left (hx.1.mono_set (hsub ht))
        (hx.1.mono_set (hsub hs)), hx.2 t ht, hx.2 s hs, ← hxt, ← hxs,
      sub_sub_sub_cancel_right]
  have hmean : Integrable (fun x => ‖rightMean h (U t) x - rightMean h (U s) x‖)
      (dx (L-h)) :=
    ((rightMean_integrable h (hc t ht).1).sub (rightMean_integrable h (hc s hs).1)).norm
  calc
    _ ≤ ∫ x, (∫ r in Ioo s t, ‖meanSlope γ h U r x‖) ∂dx (L-h) := by
      apply integral_mono_ae hmean hi.integral_prod_right
      filter_upwards [hinc] with x hx
      rw [hx]
      exact norm_integral_le_integral_norm _
    _ = ∫ r in Ioo s t, ∫ x, ‖meanSlope γ h U r x‖ ∂dx (L-h) :=
      (integral_integral_swap hi).symm
    _ ≤ ∫ _ in Ioo s t, C*ρ :=
      setIntegral_mono_on hi.integral_prod_left (integrable_const _) measurableSet_Ioo
        (fun r hr => hb r (Ioo_subset_Icc_self (Ioo_subset_Ioo hs.1 ht.2 hr)))
    _ = _ := by
      rw [setIntegral_const, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hst), smul_eq_mul, mul_comm]

/-- Both endpoint averaging errors contribute at most hρ/2 each. -/
theorem profile_lip_interior (hg : 1 < γ) (hT : 0 < T) (hh : 0 < h) (hl : h < L)
    (hu : Admissible γ L T U) (hc : TimeContinuous L T U)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t)
    (hb : ∀ r ∈ Icc 0 T, (∫ x, ‖meanSlope γ h U r x‖ ∂dx (L-h)) ≤ C*ρ)
    (hr : 0 < ρ) (hvt : tv L (U t) ≤ ENNReal.ofReal ρ)
    (hvs : tv L (U s) ≤ ENNReal.ofReal ρ) :
    (∫ x, ‖U t x - U s x‖ ∂dx (L-h)) ≤ C*ρ*(t-s) + h*ρ := by
  have hu' {r : ℝ} (hr : r ∈ Icc 0 T) : Integrable (U r) (dx (L-h)) :=
    IntegrableOn.mono_set (hc r hr).1 (Ioo_subset_Ioo le_rfl (sub_le_self L hh.le))
  have hv {r : ℝ} (hr : r ∈ Icc 0 T) : Integrable (rightMean h (U r)) (dx (L-h)) :=
    rightMean_integrable h (hc r hr).1
  have herr {r : ℝ} (hr : r ∈ Icc 0 T) :
      Integrable (fun x => ‖rightMean h (U r) x - U r x‖) (dx (L-h)) :=
    ((hv hr).sub (hu' hr)).norm
  have hmean : Integrable (fun x => ‖rightMean h (U t) x - rightMean h (U s) x‖)
      (dx (L-h)) := ((hv ht).sub (hv hs)).norm
  have htri (x : ℝ) : ‖U t x - U s x‖ ≤ ‖rightMean h (U t) x - U t x‖ +
      ‖rightMean h (U t) x - rightMean h (U s) x‖ + ‖rightMean h (U s) x - U s x‖ := by
    simp only [← dist_eq_norm]
    rw [dist_comm (rightMean h (U t) x) (U t x)]
    exact dist_triangle4 _ _ _ _
  have hi : Integrable (fun x => ‖U t x - U s x‖) (dx (L-h)) := ((hu' ht).sub (hu' hs)).norm
  refine le_trans (integral_mono hi (((herr ht).add hmean).add (herr hs)) htri) ?_
  simp only [Pi.add_apply]
  have hsum : Integrable (fun x => ‖rightMean h (U t) x - U t x‖ +
      ‖rightMean h (U t) x - rightMean h (U s) x‖) (dx (L-h)) := (herr ht).add hmean
  rw [integral_add hsum (herr hs), integral_add (herr ht) hmean]
  have hm := mean_lip hg hT hh hl hu hc hs ht hst hb
  have h₁ := rightMean_translation hh hl hr hvt
  have h₂ := rightMean_translation hh hl hr hvs
  exact (add_le_add (add_le_add h₁ hm) h₂).trans_eq (by ring)

end Glass
