import AcousticDensity12
import JumpDensity12

/-! Integrating the pointwise shock density yields the measure comparison
in (3.10). Zero derivative outside the moving jumps is essential here. -/
noncomputable section
open Set MeasureTheory Filter Metric
namespace Glass.JumpSign12
open New12 EntropyLocal12
variable {γ L T ρ r C : ℝ} {p : State} {U : Path} {μ ν : Measure Plane}

theorem JumpLaw.order [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : JumpLaw γ L T U μ ν) (hL : 0 < L) (hρ : 0 < ρ) (hr : ρ ≤ r)
    (hb : Budget L T p ρ U) (hC : AcousticEstimate γ r C p) :
    μ ≤ ENNReal.ofReal (C*ρ^2) • ν := by
  obtain ⟨F,G,_,_,htr⟩ := borel_traces hL hb.1
  have hd : ∀ᵐ z ∂ν, μ.rnDeriv ν z ≤ ENNReal.ofReal (C*ρ^2) := by
    filter_upwards [h.2.2,Measure.ae_rnDeriv_ne_zero_imp_of_ae (ν:=ν) h.2.1,
      Measure.rnDeriv_lt_top μ ν] with z hz hs hf
    by_cases h₀ : μ.rnDeriv ν z = 0
    · exact h₀.trans_le bot_le
    obtain ⟨hi,_,u,v,s,hne,hsp,hu,hv,ht,hw,hRH,_⟩ := hs h₀
    obtain ⟨g,he,tr⟩ := near_traces hρ (hb.2 z.1 (Ioo_subset_Icc_self hi.1))
    obtain ⟨u',hu',v',hv',ht'⟩ := tr z.2 hi.2
    obtain ⟨hf₁,hg₁⟩ := htr z.1 hi.1 z.2 hi.2 _ _ ht
    obtain ⟨hf₂,hg₂⟩ := htr z.1 hi.1 z.2 hi.2 _ _ (ht'.trace hi.2 he)
    have hu'' : u ∈ closedBall p ρ := (hf₂.symm.trans hf₁) ▸ hu'
    have hv'' : v ∈ closedBall p ρ := (hg₂.symm.trans hg₁) ▸ hv'
    obtain ⟨hpos,hd⟩ := hz.1 hi u v s hu hv hne hsp hw
    have h' := hd.trans_le (hC ρ hρ hr u hu'' v hv'' s hne hRH hpos)
    exact (ENNReal.ofReal_toReal hf.ne).symm.trans_le (ENNReal.ofReal_le_ofReal h')
  intro A
  rw [Measure.smul_apply,smul_eq_mul,← Measure.setLIntegral_rnDeriv h.1 A]
  exact (lintegral_mono_ae (ae_restrict_of_ae hd)).trans_eq
    (by rw [lintegral_const,Measure.restrict_apply_univ])

end Glass.JumpSign12
