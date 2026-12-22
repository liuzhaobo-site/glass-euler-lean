import CompactGain12
import TraceLiu12

/-! Section 3 on a compact reference set. The jump hypotheses mention
neither the Rankine–Hugoniot relations nor the physical range of the two
traces. The local budget and weak equations give those conclusions. -/
open Set MeasureTheory Glass.EntropyLocal12
namespace Glass.JumpSign12

theorem compact_admissibility {γ : ℝ} (hg : 1 < γ) {K : Set State}
    (hc : IsCompact K) (hk : K ⊆ {u | Physical γ u}) :
    ∃ r C D : ℝ, 0 < r ∧ 0 < C ∧ 0 < D ∧ ∀ p ∈ K,
      ∀ L T ρ : ℝ, 0 < L → 0 < T → 0 < ρ → ρ ≤ r →
      ∀ U, Budget L T p ρ U → StripMeasurable L T U → Conservation γ L T U →
        TimeLip L T U ∧
        (Admissible γ L T U ↔ MovingLiu γ L T U) ∧
        (Admissible γ L T U ↔ LaxAE γ L T U) ∧
        (MovingLiu γ L T U → Sharp310 γ L T ρ C D U) := by
  obtain ⟨r,C,D,hr,hC,hD,gain⟩ := compact_gain hg hc hk
  refine ⟨r,C,D,hr,hC,hD,?_⟩
  intro p hp L T ρ hL hT hρ hs U hb hm hw
  have hb' : Metric.closedBall p ρ ⊆ {u | Physical γ u} :=
    (Metric.closedBall_subset_closedBall hs).trans (gain p hp).1
  have hl := admissible_iff_moving hg hL hT hρ hb' hb hm hw
  exact ⟨conservation_timeLip hg hL hT hρ hb' hb hm hw,hl,
    admissible_iff_lax hg hL hT hρ hb' hb hm hw,
    fun h => (gain p hp).2 L T ρ hL hT hρ hs U (hl.mpr h) hb⟩

end Glass.JumpSign12
