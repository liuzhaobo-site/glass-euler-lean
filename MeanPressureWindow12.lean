import MeanPressureBound12
import MeanCenter12
open MeasureTheory Set Metric Filter
open scoped ENNReal
noncomputable section
namespace Glass.New12

theorem pressure_residual_window {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ L ρ h : ℝ, 0 ≤ ρ → ρ ≤ r → 0 < h →
      ∀ f, Near L p ρ f → ∀ x ∈ Ioo 0 (L-h),
        ‖fluxResidual γ h f x‖ ≤ C*h⁻¹*(ρ*(∫ y in Ioo (0:ℝ) h,
            |pressure γ (f (x+y))-pressure γ (f x)|)+
          ∫ y in Ioo (0:ℝ) h, (f (x+y) 1-f x 1)^2) := by
  obtain ⟨R,hR,hphys⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  obtain ⟨r,C,hr,hC,est⟩ := mean_pressure_residual hg hp
  refine ⟨min r R,2*C,by positivity,by positivity,?_⟩
  intro L ρ h hρ hρr hh f hf x hx
  let μ := (ENNReal.ofReal h)⁻¹ • dx h
  have hne := (ENNReal.ofReal_pos.mpr hh).ne'
  have : IsProbabilityMeasure μ := by
    constructor
    simp only [μ,Measure.smul_apply,smul_eq_mul,dx,Measure.restrict_apply_univ,
      Real.volume_Ioo,sub_zero,ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top]
  let g := fun y => f (x+y)
  have hi : Integrable g μ :=
    (rightMean_inner hx hf.1).smul_measure (ENNReal.inv_ne_top.mpr hne)
  have hb : ∀ᵐ y ∂dx L, f y ∈ closedBall p ρ := by
    simpa only [mem_closedBall,dist_eq_norm] using near_ae hρ hf
  have hb' : ∀ᵐ y ∂μ, g y ∈ closedBall p ρ :=
    (window_ae hx hb).filter_mono (Measure.ae_mono' Measure.smul_absolutelyContinuous)
  have he := est ρ hρ (hρr.trans (min_le_left _ _)) μ g hi hb'
  have hF := local_flux_integrable hphys hi (hb'.mono fun y hy => closedBall_subset_closedBall
    (hρr.trans (min_le_right _ _)) hy)
  have hP : Integrable (fun y => pressure γ (g y)) μ := (EuclideanSpace.proj 1 : State →L[ℝ] ℝ).integrable_comp hF
  have hV : Integrable (fun y => g y 1) μ := (EuclideanSpace.proj 1 : State →L[ℝ] ℝ).integrable_comp hi
  have hv : ∀ᵐ y ∂μ, ‖g y 1‖ ≤ |p 1|+ρ := hb'.mono fun y hy => by
    have h := PiLp.norm_apply_le (g y-p) 1
    change ‖g y 1-p 1‖ ≤ ‖g y-p‖ at h
    have h₁ := h.trans (by simpa only [mem_closedBall,dist_eq_norm] using hy)
    rw [Real.norm_eq_abs] at h₁ ⊢
    have h₂ := abs_sub_le (g y 1) (p 1) 0
    simp only [sub_zero] at h₂
    linarith
  have hV₂ : Integrable (fun y => (g y 1)^2) μ := by
    simpa only [pow_two] using hV.mul_bdd hV.aestronglyMeasurable hv
  have ha := centered_abs_le hP (pressure γ (f x))
  have hv₂ := centered_sq_le hV hV₂ (f x 1)
  have hu : (∫ y, g y 1 ∂μ) = (∫ y, g y ∂μ) 1 := (EuclideanSpace.proj 1 : State →L[ℝ] ℝ).integral_comp_comm hi
  rw [hu] at hv₂
  have hnonneg : 0 ≤ ∫ y, (g y 1-f x 1)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hbound := he.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ha hρ) hv₂) hC.le)
  have hbound' : ‖(∫ y, flux γ (g y) ∂μ)-flux γ (∫ y, g y ∂μ)‖ ≤
      2*C*(ρ*(∫ y, |pressure γ (g y)-pressure γ (f x)| ∂μ)+(∫ y, (g y 1-f x 1)^2 ∂μ)) :=
    hbound.trans (by nlinarith only [mul_nonneg hC.le hnonneg])
  simp only [μ,g,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hh.le,
    dx,smul_eq_mul] at hbound'
  unfold fluxResidual rightMean
  simp only [Function.comp_apply]
  exact hbound'.trans_eq (by ring)

end Glass.New12
