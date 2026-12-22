import Paper.Sections.Residual
import Paper.Sections.EntropyPair
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
namespace Glass.New12

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem centered_product {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    Integrable (fun x => (f x - ∫ y, f y ∂μ) * (g x - ∫ y, g y ∂μ)) μ ∧
    (∫ x, (f x - ∫ y, f y ∂μ) * (g x - ∫ y, g y ∂μ) ∂μ) =
      (∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  let a := ∫ y, f y ∂μ
  let b := ∫ y, g y ∂μ
  have hId : (fun x => (f x-a)*(g x-b)) = fun x => f x*g x-a*g x-b*f x+a*b := by
    funext x; ring
  have ha := hg.const_mul a
  have hb := hf.const_mul b
  have h₁ : Integrable (fun x => f x*g x-a*g x) μ := hfg.sub ha
  have h₂ : Integrable (fun x => f x*g x-a*g x-b*f x) μ := h₁.sub hb
  have hi : Integrable (fun x => f x*g x-a*g x-b*f x+a*b) μ :=
    h₂.add (integrable_const _)
  change Integrable (fun x => (f x-a)*(g x-b)) μ ∧ _
  refine ⟨hId.symm ▸ hi,?_⟩
  change (∫ x, (f x-a)*(g x-b) ∂μ) = (∫ x, f x*g x ∂μ)-a*b
  rw [hId,integral_add h₂ (integrable_const _),integral_sub h₁ hb,
    integral_sub hfg ha,integral_const_mul,integral_const_mul,integral_const]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  change _ - a*b - b*a + a*b = _ - a*b
  ring

theorem centered_bound {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x * g x) μ) {R : ℝ}
    (hb : ∀ᵐ x ∂μ, |g x-∫ y, g y ∂μ| ≤ R) :
    |(∫ x, f x*g x ∂μ) - (∫ x, f x ∂μ)*(∫ x, g x ∂μ)| ≤
      R*(∫ x, |f x-∫ y, f y ∂μ| ∂μ) := by
  obtain ⟨hi,he⟩ := centered_product hf hg hfg
  rw [← he,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hj := (hf.sub (integrable_const (∫ y, f y ∂μ))).norm.const_mul R
  rw [← integral_const_mul]
  refine integral_mono_ae hi.norm ?_ ?_
  · simpa only [Real.norm_eq_abs,Pi.sub_apply] using hj
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs,abs_mul,mul_comm R]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

/-- Exact splitting of the flux of the mean into two pressure covariances
and the velocity variance. -/
theorem mean_flux_covariance {γ : ℝ} (f : Profile) (hf : Integrable f μ)
    (hphys : ∀ᵐ x ∂μ, Physical γ (f x)) (hu : 0 < (∫ x, f x ∂μ) 0)
    (hP : Integrable (fun x => pressure γ (f x)) μ)
    (hPT : Integrable (fun x => pressure γ (f x)*f x 0) μ)
    (hPV : Integrable (fun x => pressure γ (f x)*f x 1) μ)
    (hV₂ : Integrable (fun x => (f x 1)^2) μ) :
    let u := ∫ x, f x ∂μ
    let P := ∫ x, pressure γ (f x) ∂μ
    let covT := (∫ x, pressure γ (f x)*f x 0 ∂μ)-P*u 0
    let covV := (∫ x, pressure γ (f x)*f x 1 ∂μ)-P*u 1
    let varV := ∫ x, (f x 1-u 1)^2 ∂μ
    (u 0)*(pressure γ u-P) = covT+(γ-1)/2*varV ∧
    (∫ x, flux γ (f x) ∂μ) - flux γ u =
      triple 0 (P-pressure γ u) (covV+(P-pressure γ u)*u 1) := by
  intro u P covT covV varV
  have hi (i : Fin 3) : Integrable (fun x => f x i) μ := (EuclideanSpace.proj i : State →L[ℝ] ℝ).integrable_comp hf
  have he (i : Fin 3) : (∫ x, f x i ∂μ) = u i := (EuclideanSpace.proj i : State →L[ℝ] ℝ).integral_comp_comm hf
  have hfl : Integrable (fun x => flux γ (f x)) μ := by
    apply integrable_piLp_iff.2
    intro i
    fin_cases i
    · exact (hi 1).neg
    · exact hP
    · exact hPV
  have henergy : (γ-1)*u 2 = (∫ x, pressure γ (f x)*f x 0 ∂μ)+(γ-1)/2*(∫ x, (f x 1)^2 ∂μ) := by
    rw [← he 2,← integral_const_mul,← integral_const_mul,← integral_add hPT (hV₂.const_mul _)]
    apply integral_congr_ae
    filter_upwards [hphys] with x hx
    have hτ := hx.1.ne'
    unfold pressure
    field_simp
    ring
  have hvar := (centered_product (hi 1) (hi 1) (by simpa only [pow_two] using hV₂)).2
  simp only [← pow_two,he] at hvar
  constructor
  · have hτ : u 0 ≠ 0 := hu.ne'
    unfold pressure covT varV
    rw [show (∫ x, (f x 1 - u 1)^2 ∂μ) = (∫ x, (f x 1)^2 ∂μ)-(u 1)^2 by linarith only [hvar]]
    have hh : u 0*((γ-1)/u 0*(u 2-u 1^2/2)-P) = (γ-1)*(u 2-u 1^2/2)-P*u 0 := by
      field_simp
    rw [hh]
    linarith only [henergy]
  · ext i
    have h : (∫ x, (flux γ (f x)) i ∂μ) = (∫ x, flux γ (f x) ∂μ) i :=
      (EuclideanSpace.proj i : State →L[ℝ] ℝ).integral_comp_comm hfl
    fin_cases i
    · change (∫ x, flux γ (f x) ∂μ) 0 - -(u 1) = 0
      change (∫ x, (flux γ (f x)) 0 ∂μ) = (∫ x, flux γ (f x) ∂μ) 0 at h
      rw [← h]
      change (∫ x, -f x 1 ∂μ) - -(u 1) = 0
      rw [integral_neg,he]; ring
    · change (∫ x, flux γ (f x) ∂μ) 1 - pressure γ u = P-pressure γ u
      change (∫ x, (flux γ (f x)) 1 ∂μ) = (∫ x, flux γ (f x) ∂μ) 1 at h
      rw [← h] <;> rfl
    · change (∫ x, flux γ (f x) ∂μ) 2 - pressure γ u*u 1 = covV+(P-pressure γ u)*u 1
      change (∫ x, (flux γ (f x)) 2 ∂μ) = (∫ x, flux γ (f x) ∂μ) 2 at h
      rw [← h]
      change (∫ x, pressure γ (f x)*f x 1 ∂μ)-pressure γ u*u 1 = _
      unfold covV
      ring
end Glass.New12
