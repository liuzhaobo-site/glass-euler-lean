import Paper.Sections.Cone
import Paper.Sections.ConeIntegral
import Paper.Sections.Travel

open Set MeasureTheory Filter
namespace Glass

variable {γ L T ρ a b C : ℝ} {p u v : State} {U : Path}

/-- Persistence on the open contracting cone, with every time slice including T. -/
theorem conePersistence (hg : 1 < γ) (hT : 0 < T) (hu : Admissible γ L T U)
    (hc : TimeContinuous L T U) (hp : Physical γ u)
    (ha : 0 ≤ a) (hb : b ≤ L) (hC : 0 < C)
    (hbound : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L,
      |relativeFlux γ u (U t x)| ≤ C * relativeEntropy γ u (U t x))
    (hi : ∀ᵐ x ∂dx L, x ∈ Ioo a b → U 0 x = u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ x ∂dx L, x ∈ Ioo (a + C*t) (b - C*t) → U t x = u :=
  cone_of_integral hg hT hu hc hp hi (cone_integral hg hu ha hb hC hbound) ht

/-- One speed uniformly covers subintervals, data, lengths and budgets. -/
theorem travel_piece (hg : 1 < γ) (hp : Physical γ p) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ L T ρ : ℝ, 0 ≤ ρ → ρ ≤ r → ∀ u v : State, Physical γ u → ‖u-p‖ ≤ r →
    u ≠ v → ∀ a b : ℝ, 0 ≤ a → b ≤ L → ∀ f : Profile,
    (∀ᵐ x ∂dx L, x ∈ Ioo a b → f x = u) →
    Reach γ L T p ρ f v → (b-a)/(2*C) ≤ T := by
  obtain ⟨r,C,hr,hC,speed⟩ := local_cone_speed hg hp
  refine ⟨r,C,hr,hC,?_⟩
  intro L T ρ hρ hρr u v hu hur hne a b ha hb f hf h
  obtain ⟨hT,_,U,hU,hB,hi,ht⟩ := h
  have hi' : ∀ᵐ x ∂dx L, x ∈ Ioo a b → U 0 x = u := by
    filter_upwards [hi,hf] with x hx hx' using fun he => hx.trans (hx' he)
  exact cone_constant_exclusion ha hb hC hT hne ht
    (conePersistence hg hT hU hB.1 hu ha hb hC (speed u hur L T ρ hρ hρr U hB)
      hi' (right_mem_Icc.mpr hT.le))

theorem travel_pair (hg : 1 < γ) (hp : Physical γ p) :
    ∃ r k : ℝ, 0 < r ∧ 0 < k ∧ ∀ L T ρ : ℝ, 0 < L → 0 ≤ ρ → ρ ≤ r →
    ∀ u v : State, Physical γ u → ‖u-p‖ ≤ r → u ≠ v →
    T ∈ PairTimes γ L p ρ u v → k * L ≤ T ∧ entropy γ u ≤ entropy γ v := by
  obtain ⟨r,C,hr,hC,h⟩ := travel_piece hg hp
  refine ⟨r,1/(2*C),hr,by positivity,?_⟩
  intro L T ρ hL hρ hρr u v hu hur hne hT
  have ht := h L T ρ hρ hρr u v hu hur hne 0 L le_rfl le_rfl (const u)
    (Eventually.of_forall fun _ _ => rfl) hT
  exact ⟨by rw [one_div, inv_mul_eq_div]; simpa using ht, reach_entropy hg hL hT⟩

theorem travel_halves (hg : 1 < γ) (hp : Physical γ p) :
    ∃ r k : ℝ, 0 < r ∧ 0 < k ∧ ∀ L T ρ : ℝ, 0 < L → 0 ≤ ρ → ρ ≤ r →
    ∀ u : State, Physical γ u → ‖u-p‖ ≤ r → p ≠ u →
    ∀ v, Reach γ L T p ρ (fun x => if x < L/2 then p else u) v → k * L ≤ T := by
  obtain ⟨r,C,hr,hC,h⟩ := travel_piece hg hp
  refine ⟨r,1/(4*C),hr,by positivity,?_⟩
  intro L T ρ hL hρ hρr u hu hur hne v hT
  by_cases hv : p = v
  · have ht := h L T ρ hρ hρr u v hu hur (hv ▸ hne.symm) (L/2) L
      (by positivity) le_rfl _ (Eventually.of_forall fun x hx => ite_eq_right (not_lt.mpr hx.1.le)) hT
    exact le_trans (le_of_eq (by ring)) ht
  · have ht := h L T ρ hρ hρr p v hp (by simpa using hr.le) hv 0 (L/2)
      le_rfl (by linarith) _ (Eventually.of_forall fun x hx => ite_eq_left hx.2) hT
    exact le_trans (le_of_eq (by ring)) ht

end Glass
