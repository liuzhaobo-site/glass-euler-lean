import JumpDensity12
import EntropyGrowth12
import PressureNonzero12
import PressurePolar12

/-! The absolute continuity step in §3, before the quantitative estimate.
A pressure-null part of the production would have zero relative pressure
density at an actual shock. This contradicts its nonzero pressure jump. -/
noncomputable section
open Set MeasureTheory Filter Metric
namespace Glass.JumpSign12
open New12 EntropyLocal12
variable {γ L T ρ : ℝ} {p : State} {U : Path} {μ ν : Measure Plane}

theorem direct_ac (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (ha : Admissible γ L T U)
    (hm : VariationMeasure L T (entField γ U) (1,0) μ)
    (hn : VariationMeasure L T (logP γ U) (0,1) ν) : μ ≪ ν := by
  have : IsFiniteMeasure μ := hm.1
  have : IsFiniteMeasure ν := hn.1
  have hs : ∀ᵐ z ∂μ, z ∈ μ.support := Measure.support_mem_ae
  have hrn : ∀ᵐ z ∂μ, ν.rnDeriv μ z ≠ 0 := by
    filter_upwards [shock_carrier hg hL hT hr hk hb ha hm,hs,
      Besicovitch.ae_tendsto_rnDeriv ν μ] with z hz hs hd
    obtain ⟨hi,_,u,v,s,_,_,_,_,_,ht,_,_,hq,_⟩ := hz
    intro h
    rw [h] at hd
    exact pressure_nonzero hg ha hb hn hi ht hq hs (entropy_growth hg hT ha hb.1 hm z hi) hd
  intro A hA
  rw [measure_eq_zero_iff_ae_notMem] at hA ⊢
  filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae (ν:=μ) hA,hrn] with z hz he using hz he

theorem direct_jump_law (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (ha : Admissible γ L T U)
    (hm : VariationMeasure L T (entField γ U) (1,0) μ)
    (hn : VariationMeasure L T (logP γ U) (0,1) ν) : JumpLaw γ L T U μ ν := by
  obtain ⟨g,_,hi,hg₁,hg₂⟩ := hn.polar (logP_integrable ha)
  exact jump_law hg hL hT hr hk hb ha hm hn (direct_ac hg hL hT hr hk hb ha hm hn)
    ⟨g,hi,hg₁,hg₂⟩

end Glass.JumpSign12
