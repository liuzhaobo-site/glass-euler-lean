import JumpDensity12
import CompactGain12
import PressurePolar12

/-! The two extra assertions in the paragraph before (3.10), for
the very same measures as the uniform estimates on the open strip. -/
noncomputable section
open Set MeasureTheory Filter Metric
namespace Glass.JumpSign12
open New12 EntropyLocal12

theorem compact_jump_gain {γ : ℝ} (hg : 1 < γ) {K : Set State} (hc : IsCompact K)
    (hk : K ⊆ {p | Physical γ p}) :
    ∃ r C D : ℝ, 0 < r ∧ 0 < C ∧ 0 < D ∧ ∀ p ∈ K,
      closedBall p r ⊆ {u | Physical γ u} ∧
      ∀ L T ρ : ℝ, 0 < L → 0 < T → 0 < ρ → ρ ≤ r →
      ∀ U, Admissible γ L T U → Budget L T p ρ U →
        Sharp310 γ L T ρ C D U ∧
        ∀ μ ν : Measure Plane, VariationMeasure L T (entField γ U) (1,0) μ →
          VariationMeasure L T (logP γ U) (0,1) ν → JumpLaw γ L T U μ ν := by
  obtain ⟨r,C,D,hr,hC,hD,hg'⟩ := compact_gain hg hc hk
  refine ⟨r,C,D,hr,hC,hD,?_⟩
  intro p hp
  obtain ⟨hball,pr⟩ := hg' p hp
  refine ⟨hball,?_⟩
  intro L T ρ hL hT hρ hs U hu hb
  have h := pr L T ρ hL hT hρ hs U hu hb
  refine ⟨h,?_⟩
  intro μ ν hm hn
  obtain ⟨μ',ν',hm',hn',_,hle,_⟩ := h
  rw [hm'.unique hm,hn'.unique hn] at hle
  have hac : μ ≪ ν := by
    intro A hA
    refine nonpos_iff_eq_zero.mp ((hle A).trans_eq ?_)
    rw [Measure.smul_apply,smul_eq_mul,hA,mul_zero]
  obtain ⟨g,_,hi,hg₁,hg₂⟩ := hn.polar (logP_integrable hu)
  exact jump_law hg hL hT hρ ((closedBall_subset_closedBall hs).trans hball) hb hu hm hn hac
    ⟨g,hi,hg₁,hg₂⟩

end Glass.JumpSign12
