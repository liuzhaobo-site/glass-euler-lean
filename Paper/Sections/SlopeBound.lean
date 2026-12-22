import Paper.Sections.Evolution
import Paper.Sections.Residual

/-! Spatial L¹ bounds on the time derivative of the right average. -/
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology ContDiff
namespace Glass

variable {γ L ρ h t : ℝ} {p : State} {U : Path}

theorem meanSlope_slice_integrable (hh : 0 ≤ h)
    (hf : Integrable (flux γ ∘ U t) (dx L)) :
    Integrable (meanSlope γ h U t) (dx (L-h)) := by
  have hi : IntegrableOn (flux γ ∘ U t) (Ioo 0 L) := hf
  exact ((hi.mono_set (Ioo_subset_Ioo le_rfl (sub_le_self L hh))).sub
    (shifted_slice_integrable hh hf)).smul h⁻¹

/-- The flux Lipschitz constant and physical ball are fixed before the
choice of spatial interval, amplitude, averaging scale and time slice. -/
theorem slope_bound_with_integrable (hg : 1 < γ) (hp : Physical γ p) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ L ρ h : ℝ, 0 < ρ → ρ ≤ r → 0 < h → h < L →
      ∀ U : Path, ∀ t, Near L p ρ (U t) →
        Integrable (meanSlope γ h U t) (dx (L-h)) ∧
        (∫ x, ‖meanSlope γ h U t x‖ ∂dx (L-h)) ≤ C * ρ := by
  obtain ⟨r,hr,hK⟩ := nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  obtain ⟨M,hM⟩ := ((flux_smooth γ).mono hK).exists_lipschitzOnWith
    (by decide) (convex_closedBall p r) (isCompact_closedBall p r)
  refine ⟨r,(M : ℝ) + 1,hr,by positivity,?_⟩
  intro L ρ h hρ hρr hh hl U t ht
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have hb : ∀ᵐ x ∂dx L, U t x ∈ closedBall p r := by
    filter_upwards [near_ae hρ.le ht] with x hx
    rw [mem_closedBall,dist_eq_norm]
    exact hx.trans hρr
  have hi := meanSlope_slice_integrable (U := U) (t := t) hh.le
    (local_flux_integrable hK ht.1 hb)
  have hv : tv L (U t) ≤ ENNReal.ofReal ρ := (le_add_left le_rfl).trans ht.2
  refine ⟨hi, le_trans (integral_mono_ae hi.norm
    ((tv_difference_integrable hh.le hv).norm.const_mul (h⁻¹ * (M : ℝ))) ?_) ?_⟩
  · have hs : Ioo 0 (L-h) ⊆ Ioo 0 L := Ioo_subset_Ioo le_rfl (sub_le_self L hh.le)
    have hm : MapsTo (fun x => x+h) (Ioo 0 (L-h)) (Ioo 0 L) :=
      fun _ hx => ⟨add_pos hx.1 hh, lt_sub_iff_add_lt.mp hx.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hb,
      ((measurePreserving_add_right volume h).quasiMeasurePreserving.restrict hm).ae hb]
      with x hx hy
    rw [meanSlope, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hh).le, mul_assoc, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (hM.norm_sub_le hy hx) (inv_pos.mpr hh).le
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (tv_translation hh hl hρ hv)
      (by positivity : 0 ≤ h⁻¹ * (M : ℝ))).trans ?_
    field_simp
    nlinarith

theorem slope_bound (hg : 1 < γ) (hp : Physical γ p) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ L ρ h : ℝ, 0 < ρ → ρ ≤ r → 0 < h → h < L →
      ∀ U : Path, ∀ t, Near L p ρ (U t) →
        (∫ x, ‖meanSlope γ h U t x‖ ∂dx (L-h)) ≤ C * ρ := by
  obtain ⟨r,C,hr,hC,hb⟩ := slope_bound_with_integrable hg hp
  exact ⟨r,C,hr,hC,fun L ρ h hρ hρr hh hl U t ht => (hb L ρ h hρ hρr hh hl U t ht).2⟩

/-- Removing the right boundary strip in the distance between two fixed
spatial representatives. No pointwise endpoint values are used. -/
theorem l1_exhaust {f g : Profile} (hL : 0 < L)
    (hf : Integrable f (dx L)) (hg : Integrable g (dx L)) :
    Tendsto (fun h => l1 (L-h) f g) (𝓝[>] 0) (𝓝 (l1 L f g)) := by
  let F := fun x => ‖f x - g x‖
  have hi : IntervalIntegrable F volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr (hf.sub hg).norm
  have hc := (hi.absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) left_mem_uIcc).continuousOn
  rw [uIcc_of_le hL.le] at hc
  have hsub : Tendsto (fun h => L - h) (𝓝[>] 0) (𝓝[Icc 0 L] L) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [sub_zero, id_eq] using
        (tendsto_const_nhds (x := L)).sub (tendsto_id.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    · filter_upwards [Ioo_mem_nhdsGT hL] with h hh
      exact ⟨(sub_pos.mpr hh.2).le, sub_le_self _ hh.1.le⟩
  have he {a : ℝ} (ha : 0 ≤ a) : (∫ x in (0:ℝ)..a, F x) = l1 a f g := by
    rw [intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo]
    rfl
  rw [← he hL.le]
  apply ((hc L (right_mem_Icc.mpr hL.le)).tendsto.comp hsub).congr'
  filter_upwards [Ioo_mem_nhdsGT hL] with h hh using he (sub_pos.mpr hh.2).le

end Glass
