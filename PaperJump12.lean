import DirectJump12
import DensityOrder12
import SharpOrder12

/-! §3: derive the jump law first. Its pointwise estimate gives the
measure order and then all the integral comparisons in (3.10). -/
noncomputable section
open Set MeasureTheory Metric
namespace Glass.JumpSign12
open New12 EntropyLocal12

theorem paper_jump_gain {γ : ℝ} (hg : 1 < γ) {K : Set State} (hc : IsCompact K)
    (hk : K ⊆ {p | Physical γ p}) :
    ∃ r C D : ℝ, 0 < r ∧ 0 < C ∧ 0 < D ∧ ∀ p ∈ K,
      closedBall p r ⊆ {u | Physical γ u} ∧
      ∀ L T ρ : ℝ, 0 < L → 0 < T → 0 < ρ → ρ ≤ r →
      ∀ U, Admissible γ L T U → Budget L T p ρ U →
        Sharp310 γ L T ρ C D U ∧
        ∀ μ ν : Measure Plane, VariationMeasure L T (entField γ U) (1,0) μ →
          VariationMeasure L T (logP γ U) (0,1) ν → JumpLaw γ L T U μ ν := by
  obtain ⟨r,C,hr,hC,hac⟩ := compact_acoustic hg hc hk
  obtain ⟨r₀,D,hr₀,hD,hpr⟩ := uniform_pressure hg hc hk
  have bound : EntropyBound γ := fun {_ _ _} hL hT hu hc _ hφ hb =>
    entropy_derivative_bound hg hL hT hu hc hφ hb
  refine ⟨min r r₀,C,D,lt_min hr hr₀,hC,hD,?_⟩
  intro p hp
  obtain ⟨hball,est⟩ := hac p hp
  refine ⟨(closedBall_subset_closedBall (min_le_left _ _)).trans hball,?_⟩
  intro L T ρ hL hT hρ hs U hu hb
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs
  have hP t ht := (hpr p hp).2 L ρ hρ h₂ (U t) (hb.2 t ht)
  obtain ⟨μ,hm,_⟩ := entropy_measure hg bound hL hT hu hb.1
  obtain ⟨ν,hn,_⟩ := uniform_measure hL hT hρ hD hu hb.1 hP
  have law := direct_jump_law (μ:=μ) (ν:=ν) hg hL hT hρ ((closedBall_subset_closedBall h₁).trans hball) hb hu
  have : IsFiniteMeasure μ := hm.1
  have : IsFiniteMeasure ν := hn.1
  have hle := (law hm hn).order hL hρ h₁ hb est
  refine ⟨sharp_order hg hL hT hρ hC hD hu hb hm hn hle hP,?_⟩
  intro μ' ν' hm' hn'
  rw [hm'.unique hm,hn'.unique hn]
  exact law hm hn

end Glass.JumpSign12
