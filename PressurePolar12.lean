import PressureDensity12
import UnitPolar12

noncomputable section
open Set MeasureTheory
namespace Glass.EntropyLocal12
variable {L T : ℝ} {ν : Measure Plane} {f : Test} {v : Plane}

theorem VariationMeasure.polar (hv : VariationMeasure L T f v ν)
    (hf : IntegrableOn f (Glass.strip L T)) :
    ∃ g : Plane → ℝ, Measurable g ∧ Integrable g ν ∧ (∀ z, |g z| = 1) ∧
      ∀ ψ : Test, IsTest L T ψ → derivTest L T f v ψ = ∫ z, ψ z * g z ∂ν := by
  obtain ⟨g,hm,hi,hb,he⟩ := (hv.signed hf).density hv.2.1
  exact hv.unit_polar hm hi hb he

end Glass.EntropyLocal12

