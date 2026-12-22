import Paper.Sections.Halves
import Paper.Sections.Persistence

open Set MeasureTheory
namespace Glass

theorem travel_free {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ r k : ℝ, 0 < r ∧ 0 < k ∧ ∀ L T ρ δ : ℝ, 0 < L → 0 ≤ ρ → ρ ≤ r →
      0 < δ → δ ≤ r → T ∈ FreeTimes γ L p ρ δ → k * L ≤ T := by
  obtain ⟨r,k,hr,hk,h⟩ := travel_halves hg hp
  obtain ⟨c,d,hc,hd,pick⟩ := half_datum hg hp
  refine ⟨min r d,k,lt_min hr hd,hk,?_⟩
  intro L T ρ δ hL hρ hρr hδ hδr hfree
  obtain ⟨v,hv,hvr,he,_,_,hf⟩ := pick L δ hL hδ (hδr.trans (min_le_right _ _))
  have hne : p ≠ v := by
    rintro rfl
    linarith [mul_pos hc hδ]
  obtain ⟨q,hq⟩ := hfree.2 _ hf
  exact h L T ρ hL hρ (hρr.trans (min_le_left _ _)) v hv
    (hvr.trans (hδr.trans (min_le_left _ _))) hne q hq

theorem travel_fixed {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ r k : ℝ, 0 < r ∧ 0 < k ∧ ∀ L T ρ δ : ℝ, 0 < L → 0 ≤ ρ → ρ ≤ r →
      0 < δ → ∀ q : State, p ≠ q → T ∈ FixedTimes γ L p ρ δ q → k * L ≤ T := by
  obtain ⟨r,k,hr,hk,h⟩ := travel_pair hg hp
  refine ⟨r,k,hr,hk,?_⟩
  intro L T ρ δ hL hρ hρr hδ q hne hQ
  have ha : Near L p δ (const p) := by
    change Near L p δ (fun _ => p)
    simpa only [ite_self] using twoPiece_near (p := p) (v := p) hL hδ
      (by rw [sub_self, norm_zero]; positivity)
  exact (h L T ρ hL hρ hρr p q hp (by simpa using hr.le) hne (hQ.2 _ ha)).1

end Glass
