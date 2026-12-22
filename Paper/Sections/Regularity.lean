import Paper.Sections.SpaceTimeBV

open Set
namespace Glass

/-- Both bounds with constants fixed before the interval, the budget and the path. -/
theorem spacetime_regularity {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ r A B : ℝ, 0 < r ∧ 0 < A ∧ 0 < B ∧ ∀ L T ρ : ℝ, 0 < L → 0 < T → 0 < ρ → ρ ≤ r →
      ∀ U, Admissible γ L T U → Budget L T p ρ U →
        (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, l1 L (U t) (U s) ≤ A*ρ*|t-s|) ∧
        StripBV L T U (B*ρ*T) := by
  obtain ⟨r,A,hr,ha,h⟩ := time_lip hg hp
  obtain ⟨q,B,hq,hb,k⟩ := strip_bv hg hp
  refine ⟨min r q,A,B,lt_min hr hq,ha,hb,?_⟩
  intro L T ρ hL hT hρ hsmall U hu hB
  obtain ⟨hr',hq'⟩ := le_min_iff.mp hsmall
  exact ⟨h L T ρ hL hT hρ hr' U hu hB,k L T ρ hL hT hρ hq' U hu hB⟩

end Glass
