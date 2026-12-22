import SignedSame12
open Real Set
noncomputable section
namespace Glass.Interaction12

/-- Compressive same-family waves inherit the three-factor signed
Hugoniot estimate without a separate Taylor calculation. -/
theorem compressive_composition {γ : ℝ} (hg : 1 < γ) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (i : Fin 3) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ p ∈ K, ∀ a b : ℝ, 0 ≤ a → a ≤ r → 0 ≤ b → b ≤ r →
      ‖spaceWave γ i (-b) (spaceWave γ i (-a) p)-spaceWave γ i (-(a+b)) p‖ ≤ C*a*b*(a+b) := by
  obtain ⟨r,C,hr,hC,h⟩ := signed_same_family hg hK i
  refine ⟨r/2,C,by positivity,hC,?_⟩
  intro p hp a b ha ha' hb hb'
  have h₁ : |-a| ≤ r := by rw [abs_neg,abs_of_nonneg ha]; linarith
  have h₂ : |-(a+b)| ≤ r := by rw [abs_neg,abs_of_nonneg (add_nonneg ha hb)]; linarith
  have hh := h p hp (-a) (-(a+b)) h₁ h₂
  rw [show -(a+b)-(-a) = -b by ring,signedWave_compression (neg_nonpos.mpr ha),
    signedWave_compression (neg_nonpos.mpr hb),signedWave_compression (neg_nonpos.mpr (add_nonneg ha hb))] at hh
  simp only [abs_neg,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg (add_nonneg ha hb)] at hh
  exact hh.trans_eq (by ring)
end Glass.Interaction12
