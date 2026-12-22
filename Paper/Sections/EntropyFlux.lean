import Paper.Sections.ChartSystem
import Paper.Sections.EntropyChart
import Paper.Sections.Charts

namespace Glass

theorem entropy_flux_classification {γ : ℝ} {E Q : State → ℝ}
    (hg : 1 < γ) (hq : EntropyPair γ E Q) :
    ∃ A B C D : ℝ, ∀ u, Physical γ u →
      Q u = A * flux γ u 0 + B * flux γ u 1 + C * flux γ u 2 + D := by
  have h : ChartSystem γ (inChart γ E) (inChart γ Q) :=
    fun {_ _ _} ht hp => entropy_chart hg hq ht hp
  obtain ⟨A,B,C,D,hf⟩ := h.bilinear hg
  refine ⟨A,B,C,D,fun u hu => ?_⟩
  have he := hf _ (u 1) _ hu.1 hu.2
  change Q (conserved γ (primitive γ u)) = _ at he
  rw [conserved_primitive hg hu] at he
  exact he

end Glass
