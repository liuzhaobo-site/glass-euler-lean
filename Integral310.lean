import TVMeas12

/-! The ordinary Lebesgue integral in the integrated consequence of (3.10). -/
noncomputable section
open Set MeasureTheory Glass.New12
open scoped ENNReal
namespace Glass.EntropyLocal12

theorem integrated_gain {γ : ℝ} {p : State} (hg : 1 < γ) (hp : Physical γ p) :
    ∃ r C D : ℝ, 0 < r ∧ 0 < C ∧ 0 < D ∧
      ∀ L T ρ : ℝ, 0 < L → 0 < T → 0 < ρ → ρ ≤ r →
      ∀ U, Admissible γ L T U → Budget L T p ρ U →
        Integrable (fun t => (pressureTVAt γ L U t).toReal) (dx T) ∧
        (∫ x, entropy γ (U T x) - entropy γ (U 0 x) ∂dx L) ∈
          Icc 0 (C*ρ^2*(∫ t, (pressureTVAt γ L U t).toReal ∂dx T)) ∧
        C*ρ^2*(∫ t, (pressureTVAt γ L U t).toReal ∂dx T) ≤ C*D*T*ρ^3 := by
  obtain ⟨r,C,D,hr,hC,hD,h⟩ := radon_gain hg hp
  refine ⟨r,C,D,hr,hC,hD,?_⟩
  intro L T ρ hL hT hρ hs U hu hb
  obtain ⟨_,_,_,_,_,_,_,ht,hgain,hcub,_⟩ := h L T ρ hL hT hρ hs U hu hb
  obtain ⟨hi,he⟩ := pressureTVAt_integral hu hb.1
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht)
  rw [he]
  exact ⟨hi,hgain,hcub⟩

end Glass.EntropyLocal12
