import Paper.Sections.Travel
import Paper.Sections.MeanTranslation
import Paper.Sections.Commutator

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal
namespace Glass

variable {γ L ρ h : ℝ} {f : Profile} {p : State}

theorem window_ae {x : ℝ} (hx : x ∈ Ioo 0 (L-h)) {P : State → Prop}
    (hf : ∀ᵐ y ∂dx L, P (f y)) : ∀ᵐ y ∂dx h, P (f (x+y)) := by
  have hm : MapsTo (fun y => x+y) (Ioo 0 h) (Ioo 0 L) := fun y hy =>
    ⟨add_pos hx.1 hy.1, (add_lt_add_right hy.2 x).trans (lt_sub_iff_add_lt.mp hx.2)⟩
  exact ((measurePreserving_add_left volume x).quasiMeasurePreserving.restrict hm).ae hf

def fluxResidual (γ h : ℝ) (f : Profile) (x : ℝ) :=
  rightMean h (flux γ ∘ f) x - flux γ (rightMean h f x)

theorem residual_quadratic (hg : 1 < γ) (hp : Physical γ p) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ L ρ h : ℝ, 0 ≤ ρ → ρ ≤ r → 0 < h →
    ∀ f, Near L p ρ f → ∀ x ∈ Ioo 0 (L-h), rightMean h f x ∈ closedBall p ρ ∧
      ‖fluxResidual γ h f x‖ ≤ C * ρ^2 := by
  obtain ⟨r,C,hr,hC,est⟩ := flux_commutator hg hp
  refine ⟨r,C,hr,hC,?_⟩
  intro L ρ h hρ hρr hh f hf x hx
  let μ := (ENNReal.ofReal h)⁻¹ • dx h
  have hne := (ENNReal.ofReal_pos.mpr hh).ne'
  have : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.smul_apply, smul_eq_mul, dx, Measure.restrict_apply_univ,
      Real.volume_Ioo, sub_zero, ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top]
  have hi : Integrable (fun y => f (x+y)) μ :=
    (rightMean_inner hx hf.1).smul_measure (ENNReal.inv_ne_top.mpr hne)
  have hb : ∀ᵐ y ∂dx L, f y ∈ closedBall p ρ := by
    simpa only [mem_closedBall,dist_eq_norm] using near_ae hρ hf
  have he := est ρ hρ hρr μ _ hi
    ((window_ae hx hb).filter_mono (Measure.ae_mono' Measure.smul_absolutelyContinuous))
  simpa only [μ, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hh.le,
    fluxResidual, rightMean, Function.comp_apply, dx] using he

theorem local_flux_integrable {r : ℝ} (hK : closedBall p r ⊆ {u | Physical γ u})
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Integrable f μ)
    (hb : ∀ᵐ x ∂μ, f x ∈ closedBall p r) : Integrable (flux γ ∘ f) μ := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn
    ((flux_smooth γ).continuousOn.mono hK)
  exact (integrable_const M).mono'
    ((flux_measurable γ).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
    (hb.mono fun x hx => hM _ hx)

theorem residual_l1 (hg : 1 < γ) (hp : Physical γ p) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ L ρ h : ℝ, 0 < ρ → ρ ≤ r → 0 < h → h < L →
    ∀ f, Near L p ρ f →
      Integrable (fluxResidual γ h f) (dx (L-h)) ∧
      (∫ x, ‖fluxResidual γ h f x‖ ∂dx (L-h)) ≤ C*h*ρ := by
  obtain ⟨r, hr, hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds hp)
  obtain ⟨r',C,hr',_,est⟩ := residual_quadratic hg hp
  have hd : ContDiffOn ℝ 1 (flux γ) {u | Physical γ u} :=
    (flux_smooth γ).of_le (by decide)
  obtain ⟨M,hM⟩ := ((hd.locallyLipschitzOn (physical_convex hg)).mono
    hK).exists_lipschitzOnWith_of_compact (isCompact_closedBall p r)
  refine ⟨min r r', (M : ℝ) + 1, lt_min hr hr', by positivity, ?_⟩
  intro L ρ h hρ hρr hh hl f hf
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx h) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx (L-h)) := by unfold dx; infer_instance
  have hb : ∀ᵐ x ∂dx L, f x ∈ closedBall p r := by
    filter_upwards [near_ae hρ.le hf] with x hx
    rw [mem_closedBall,dist_eq_norm]
    exact hx.trans (le_min_iff.mp hρr).1
  have hv (x : ℝ) (hx : x ∈ Ioo 0 (L-h)) : rightMean h f x ∈ closedBall p r :=
    closedBall_subset_closedBall (le_min_iff.mp hρr).1
      (est L ρ h hρ.le (le_min_iff.mp hρr).2 hh f hf x hx).1
  have hi := local_flux_integrable hK hf.1 hb
  have hrm := rightMean_integrable h hf.1
  have hv' : ∀ᵐ x ∂dx (L-h), rightMean h f x ∈ closedBall p r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hv x hx
  have hres : Integrable (fluxResidual γ h f) (dx (L-h)) :=
    (rightMean_integrable h hi).sub (local_flux_integrable hK hrm hv')
  refine ⟨hres, ?_⟩
  have ht : tv L f ≤ ENNReal.ofReal ρ := (le_add_left le_rfl).trans hf.2
  have hs : Ioo 0 (L-h) ⊆ Ioo 0 L := Ioo_subset_Ioo le_rfl (sub_le_self L hh.le)
  have hdiff := rightMean_difference_prod hh.le hf.1
  have hif : Integrable f (dx (L-h)) := hf.1.mono_measure (Measure.restrict_mono hs le_rfl)
  have h₁ := hdiff.integral_norm_prod_left.const_mul (h⁻¹ * (M : ℝ))
  have h₂ := (hif.sub hrm).norm.const_mul (M : ℝ)
  refine le_trans (integral_mono_ae hres.norm (h₁.add h₂) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hs hb] with x hx hx'
    change ‖rightMean h (flux γ ∘ f) x - flux γ (rightMean h f x)‖ ≤
      h⁻¹ * (M : ℝ) * (∫ y, ‖f (x+y) - f x‖ ∂dx h) + (M : ℝ) * ‖f x - rightMean h f x‖
    refine (norm_sub_le_norm_sub_add_norm_sub _ (flux γ (f x)) _).trans
      (add_le_add ?_ (hM.norm_sub_le hx' (hv x hx)))
    apply (rightMean_sub_bound hh hi hx (flux γ (f x))).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hh).le
    rw [← integral_const_mul]
    apply integral_mono_ae ((rightMean_inner hx hi).sub (integrable_const _)).norm
      (((rightMean_inner hx hf.1).sub (integrable_const _)).norm.const_mul _)
    filter_upwards [window_ae hx hb] with y hy using hM.norm_sub_le hy hx'
  · simp only [Pi.add_apply]
    rw [integral_add h₁ h₂]
    simp only [Pi.sub_apply, integral_const_mul, norm_sub_rev (f _) (rightMean h f _)]
    have hA := tv_average_difference hh hl hρ ht
    have hB := rightMean_translation hh hl hρ ht
    refine (add_le_add (mul_le_mul_of_nonneg_left hA (by positivity :
      0 ≤ h⁻¹ * (M : ℝ))) (mul_le_mul_of_nonneg_left hB M.coe_nonneg)).trans ?_
    field_simp
    nlinarith

end Glass

