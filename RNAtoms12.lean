import RNSlope12
import PressureGrowth12
import EntropyRep12

/-! Identification of the actual Radon–Nikodym derivative on every
acoustic tangent outside a single exceptional pressure-null set. -/
noncomputable section
open Set MeasureTheory Filter Metric
namespace Glass.JumpSign12
open New12 EntropyLocal12
variable {γ L T ρ : ℝ} {p : State} {U : Path} {μ ν : Measure Plane}

def TangentDensity (γ L T : ℝ) (U : Path) (μ ν : Measure Plane) (z : Plane) : Prop :=
  z ∈ strip L T → ∀ u v : State, ∀ s : ℝ, Physical γ u → Physical γ v → u ≠ v → s ≠ 0 →
    Tangent U z (frontPath s (1-s) u v) →
      let b := |Real.log (pressure γ v)-Real.log (pressure γ u)|
      0 < b ∧ (μ.rnDeriv ν z).toReal = |s| * jump γ b / b

theorem tangent_density_ae (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (ha : Admissible γ L T U)
    (hm : VariationMeasure L T (entField γ U) (1,0) μ)
    (hn : VariationMeasure L T (logP γ U) (0,1) ν)
    (hac : μ ≪ ν)
    (polar : ∃ g : Plane → ℝ, Integrable g ν ∧ (∀ z, |g z| = 1) ∧
      ∀ ψ : Test, IsTest L T ψ → derivTest L T (logP γ U) (0,1) ψ = ∫ y, ψ y * g y ∂ν) :
    ∀ᵐ z ∂ν, TangentDensity γ L T U μ ν z := by
  have : IsFiniteMeasure μ := hm.1
  have : IsFiniteMeasure ν := hn.1
  obtain ⟨g,hg',h1,hp⟩ := polar
  have hf : Integrable (fun y => (μ.rnDeriv ν y).toReal) ν := by
    simpa only [mul_one] using (integrable_toReal_rnDeriv_mul_iff hac).mpr (integrable_const (μ:=μ) (1:ℝ))
  filter_upwards [aepoint hf,aepoint hg'] with z hz₁ hz₂
  intro hz u v s hu hv hne hs ht
  exact density_of_tangent hg ha hb hz (pressure_growth hg hL hT hr hk hb ha hn z hz)
    (fun _ h => (entropy_rep hg ha hm h).symm) hac hg' (h1 z) hp hz₂ hz₁ hu hv hne hs ht

end Glass.JumpSign12
