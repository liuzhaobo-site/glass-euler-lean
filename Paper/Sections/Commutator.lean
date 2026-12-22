import Paper.Sections.ConeIntegral
import Mathlib.Analysis.Convex.Integral

/-! A local quadratic commutator for spatial averaging of the Euler flux. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace Glass

theorem flux_commutator {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ r →
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : Profile), Integrable f μ →
      (∀ᵐ x ∂μ, f x ∈ closedBall p ρ) →
      (∫ x, f x ∂μ) ∈ closedBall p ρ ∧
      ‖(∫ x, flux γ (f x) ∂μ) - flux γ (∫ x, f x ∂μ)‖ ≤ C * ρ^2 := by
  obtain ⟨r, hr, hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds (show p ∈ {u | Physical γ u} from hp))
  have hd : ContDiffOn ℝ 1 (fderiv ℝ (flux γ)) {u | Physical γ u} :=
    (flux_smooth γ).fderiv_of_isOpen (physical_open hg) (by decide)
  obtain ⟨M,hM⟩ := ((hd.locallyLipschitzOn (physical_convex hg)).mono
    hK).exists_lipschitzOnWith_of_compact (isCompact_closedBall p r)
  refine ⟨r, 4 * (M : ℝ) + 1, hr, by positivity, ?_⟩
  intro ρ hρ hρr μ hμ f hf hball
  let v := ∫ x, f x ∂μ
  have hv : v ∈ closedBall p ρ :=
    (convex_closedBall p ρ).integral_mem isClosed_closedBall hball hf
  refine ⟨hv, ?_⟩
  have hs : closedBall p ρ ⊆ closedBall p r := closedBall_subset_closedBall hρr
  have hdist (z : State) (hz : z ∈ closedBall p ρ) : ‖z - v‖ ≤ 2 * ρ := by
    rw [← dist_eq_norm, two_mul]
    exact (dist_triangle z p v).trans (add_le_add (mem_closedBall.mp hz)
      (by rw [dist_comm]; exact mem_closedBall.mp hv))
  let A := fderiv ℝ (flux γ) v
  have ht (z : State) (hz : z ∈ closedBall p ρ) :
      ‖flux γ z - flux γ v - A (z - v)‖ ≤ (4 * (M : ℝ) + 1) * ρ^2 := by
    have hdiff (u : State) (hu : u ∈ closedBall p ρ) : DifferentiableAt ℝ (flux γ) u :=
      ((flux_smooth γ).contDiffAt ((physical_open hg).mem_nhds (hK (hs hu)))).differentiableAt
        (by simp)
    have hb (u : State) (hu : u ∈ closedBall p ρ) :
        ‖fderiv ℝ (flux γ) u - A‖ ≤ (M : ℝ) * (2 * ρ) :=
      (hM.norm_sub_le (hs hu) (hs hv)).trans
        (mul_le_mul_of_nonneg_left (hdist u hu) M.coe_nonneg)
    apply ((convex_closedBall p ρ).norm_image_sub_le_of_norm_fderiv_le'
      hdiff hb hv hz).trans
    apply (mul_le_mul_of_nonneg_left (hdist z hz) (by positivity :
      0 ≤ (M : ℝ) * (2 * ρ))).trans
    nlinarith [sq_nonneg ρ]
  obtain ⟨B,hB⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn
    ((flux_smooth γ).continuousOn.mono hK)
  have hi : Integrable (fun x => flux γ (f x)) μ := by
    refine (integrable_const B).mono'
      ((flux_measurable γ).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hball] with x hx using hB _ (hs hx)
  have hi' : Integrable (fun x => f x - v) μ := hf.sub (integrable_const _)
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun x => flux γ (f x) - flux γ v - A (f x - v))
    (hball.mono fun x hx => ht (f x) hx)
  have hi'' : Integrable (fun x => flux γ (f x) - flux γ v) μ := hi.sub (integrable_const _)
  rw [integral_sub hi'' (A.integrable_comp hi'),
    integral_sub hi (integrable_const _), A.integral_comp_comm hi',
    integral_sub hf (integrable_const _)] at h
  simpa [integral_const, v, measureReal_def] using h

end Glass

