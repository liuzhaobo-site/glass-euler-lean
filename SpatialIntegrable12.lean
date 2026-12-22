import Paper.Sections.MeanLaw

/-! The spatial entropy rate is integrable on the full inner strip,
before any decomposition into windows. -/
noncomputable section
open Set MeasureTheory Filter Metric
namespace Glass.JumpSign12
variable {γ L ρ h : ℝ} {p : State} {f : Profile} {ψ : ℝ → ℝ}

theorem spatial_integrable (hg : 1 < γ) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Near L p ρ f)
    (hd : Continuous ψ) (hh : 0 < h) (hl : h < L) :
    Integrable (fun y => ψ y * fderiv ℝ (entropy γ) (rightMean h f y)
      (h⁻¹ • (flux γ (f y) - flux γ (f (y+h))))) (dx (L-h)) := by
  have hv : ∀ᵐ x ∂dx L, f x ∈ closedBall p ρ := by
    simpa only [mem_closedBall,dist_eq_norm] using near_ae hr.le hb
  have ha := (mean_ac_pair hg hh hl hk hb.1 hv).1.continuousOn
  rw [uIcc_of_le (sub_nonneg.mpr hl.le)] at ha
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := L-h)).exists_bound_of_continuousOn hd.continuousOn
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have hfi := local_flux_integrable hk hb.1 hv
  have hi : Integrable (fun y => h⁻¹ • (flux γ (f y) - flux γ (f (y+h)))) (dx (L-h)) := by
    have hfi' : IntegrableOn (flux γ ∘ f) (Ioo 0 L) := hfi
    exact ((hfi'.mono_set (Ioo_subset_Ioo le_rfl (sub_le_self L hh.le))).sub
      (shifted_slice_integrable hh.le hfi)).smul h⁻¹
  have he : Continuous (fun p : (State →L[ℝ] ℝ) × State => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm := he.comp_aestronglyMeasurable (((ha.mono Ioo_subset_Icc_self).aestronglyMeasurable
    (μ := volume) measurableSet_Ioo).prodMk hi.aestronglyMeasurable)
  refine ((hi.norm.const_mul M).const_mul B).mono'
    (hd.aestronglyMeasurable.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [norm_mul]
  have h₁ := hB _ (Ioo_subset_Icc_self hy)
  exact mul_le_mul h₁ (((meanDS γ h f y).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hM _ (Ioo_subset_Icc_self hy)) (norm_nonneg _)))
    (norm_nonneg _) ((norm_nonneg _).trans h₁)

end Glass.JumpSign12
