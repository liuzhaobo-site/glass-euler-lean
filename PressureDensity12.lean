import PositivePart12
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Polar form for the very same open-set variation measure. -/
noncomputable section
open Set MeasureTheory
namespace Glass.EntropyLocal12
variable {L T : ℝ} {F : Test → ℝ} {μ ν : Measure Plane} {f : Test} {v : Plane}

theorem SignedBound.density (h : SignedBound L T F μ) (hreg : μ.Regular) :
    ∃ g : Plane → ℝ, Measurable g ∧ Integrable g μ ∧
      (∀ᵐ z ∂μ, |g z| ≤ 1) ∧ ∀ ψ : Test, IsTest L T ψ → F ψ = ∫ z, ψ z * g z ∂μ := by
  have : IsFiniteMeasure μ := h.fin
  obtain ⟨ν,hν,hh⟩ := h.upper hreg
  have : IsFiniteMeasure ν := hh.fin
  have ha : ν ≪ μ := Measure.absolutelyContinuous_of_le hν
  let g := fun z => 2 * (ν.rnDeriv μ z).toReal - 1
  have hm : Measurable g :=
    (measurable_const.mul (Measure.measurable_rnDeriv ν μ).ennreal_toReal).sub measurable_const
  have hb : ∀ᵐ z ∂μ, |g z| ≤ 1 := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hν] with z hz
    have hi : (ν.rnDeriv μ z).toReal ≤ 1 := by
      change ν.rnDeriv μ z ≤ (1 : ENNReal) at hz
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hz
    unfold g
    rw [abs_le]
    constructor <;> linarith only [hi,show 0 ≤ (ν.rnDeriv μ z).toReal from ENNReal.toReal_nonneg]
  have hi : Integrable g μ := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb)
  refine ⟨g,hm,hi,hb,?_⟩
  intro ψ hp
  have he := hh.rep hp
  unfold upperHalf at he
  have hu := hp.1.continuous.integrable_of_hasCompactSupport (μ := μ) hp.2.1
  have hv := hp.1.continuous.integrable_of_hasCompactSupport (μ := ν) hp.2.1
  have hj := (integrable_toReal_rnDeriv_mul_iff ha).mpr hv
  have hr (z : Plane) : ψ z * g z = 2 * ((ν.rnDeriv μ z).toReal * ψ z) - ψ z := by
    unfold g
    ring
  simp only [hr]
  rw [integral_sub (hj.const_mul 2) hu,integral_const_mul,integral_toReal_rnDeriv_mul ha]
  linarith only [he]

end Glass.EntropyLocal12

