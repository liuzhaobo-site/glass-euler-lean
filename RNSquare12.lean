import DirMass12
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! Differentiate a bounded test on shrinking centred squares against an arbitrary
locally linearly growing measure. The test need not be positive or radial. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.JumpSign12
open EntropyLocal12
variable {ν : Measure Plane} [IsFiniteMeasure ν] {f : Plane → ℝ} {z : Plane}

def LebesguePoint (ν : Measure Plane) (f : Plane → ℝ) (z : Plane) : Prop :=
  Tendsto (fun r : ℝ => ⨍ y in closedBall z r, ‖f y - f z‖ ∂ν) (𝓝[>] 0) (𝓝 0)

theorem aepoint (hf : Integrable f ν) : ∀ᵐ z ∂ν, LebesguePoint ν f z := by
  filter_upwards [(Besicovitch.vitaliFamily ν).ae_tendsto_average_norm_sub
    hf.locallyIntegrable] with z hz
  exact hz.comp (Besicovitch.tendsto_filterAt ν z)

theorem square_error (hf : Integrable f ν) (hp : LebesguePoint ν f z)
    (hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ν.real (closedBall z r) ≤ C*r)
    {φ : ℝ → Plane → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hφ : ∀ᶠ r : ℝ in 𝓝[>] 0, Continuous (φ r) ∧
      Function.support (φ r) ⊆ closedBall z r ∧ ∀ y, |φ r y| ≤ B) :
    Tendsto (fun r => r⁻¹ * (∫ y, φ r y * f y ∂ν) -
      (r⁻¹ * (∫ y, φ r y ∂ν)) * f z) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hc,hg⟩ := hC
  have hlim := (show Tendsto (fun r : ℝ => ⨍ y in closedBall z r, ‖f y - f z‖ ∂ν)
    (𝓝[>] 0) (𝓝 0) from hp).const_mul (B*C)
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hφ,hg,self_mem_nhdsWithin] with r ht hgr hr
  change 0 < r at hr
  obtain ⟨hu,hs,ht⟩ := ht
  have hb' : ∀ y, ‖φ r y‖ ≤ B := ht
  have hi : Integrable (φ r) ν :=
    (integrable_const B).mono' hu.aestronglyMeasurable (Eventually.of_forall hb')
  have hi' : Integrable (fun y => φ r y * f y) ν := by
    simpa only [mul_comm] using hf.mul_bdd hu.aestronglyMeasurable (Eventually.of_forall hb')
  let g := fun y => φ r y * f y - φ r y * f z
  let E := closedBall z r
  have hj : Integrable g ν := hi'.sub (hi.mul_const _)
  have he : (∫ y, g y ∂ν) = ∫ y in E, g y ∂ν := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have hy' : φ r y = 0 := not_ne_iff.mp (fun h => hy (hs h))
    simp [g,hy']
  have hsub : Integrable (fun y => ‖f y - f z‖) ν := (hf.sub (integrable_const _)).norm
  let A := ⨍ y in E, ‖f y - f z‖ ∂ν
  have ha : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hA : (∫ y in E, ‖f y - f z‖ ∂ν) = ν.real E * A := by
    rw [← measure_smul_average (ν.restrict E) (fun y => ‖f y - f z‖),
      measureReal_restrict_apply_univ,smul_eq_mul]
  rw [mul_assoc r⁻¹ _ (f z),← mul_sub,← integral_mul_const,
    ← integral_sub hi' (hi.mul_const (f z)),Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hr)]
  change r⁻¹ * |∫ y, g y ∂ν| ≤ B*C*A
  rw [he]
  calc
    _ ≤ r⁻¹ * (∫ y in E, B * ‖f y-f z‖ ∂ν) := by
      apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hr).le
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono hj.integrableOn.norm ((hsub.const_mul B).integrableOn) ?_)
      intro y
      change ‖φ r y * f y - φ r y * f z‖ ≤ _
      rw [← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_right (hb' y) (norm_nonneg _)
    _ = r⁻¹ * (B * (ν.real E * A)) := by rw [integral_const_mul,hA]
    _ ≤ r⁻¹ * (B * (C*r*A)) := by gcongr
    _ = B*C*A := by field_simp

end Glass.JumpSign12
