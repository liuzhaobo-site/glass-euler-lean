import Next.GroupDerivative
import Next.ActiveGaps

/-! §§7.3, 8.4. In the time derivative of a blended generator, only
members of its class contribute, also at the boundary of an active region. -/
namespace Glass.LeafTable

variable {L : ℕ} {H₀ : ℝ → ℝ} {w a b t : ℝ} {l i k : Fin L}

theorem active_deriv_zero {X : Type*} [TopologicalSpace X] {Z : X → Fin L → ℝ}
    {P : CutPattern L} {p : X} (hc : IsCutProfile H₀) (hw : 0 < w) (hz : Continuous Z)
    (h : (p,t) ∈ activeRegion H₀ w a b Z P) (hi : P l i) (hk : ¬P l k) :
    groupDerivative H₀ w (Z p) t i k = 0 := by
  have hne : ¬P i k := fun he => hk ((active_equivalence hc hw h).trans hi he)
  exact (active_cross_zero hc hw hz h hne).2

theorem pattern_deriv_zero {Z : Fin L → ℝ} (hc : IsCutProfile H₀) (hw : 0 < w)
    (hi : pattern H₀ w Z t l i) (hk : ¬pattern H₀ w Z t l k) :
    groupDerivative H₀ w Z t i k = 0 := by
  have hne : ¬0 < groupWeight H₀ w Z t i k :=
    fun he => hk ((group_equivalence hc hw Z t).trans hi he)
  exact (group_cross_zero hc hw hne).2

end Glass.LeafTable
