import SignedTransverse12
import SignedTransverseTarget12
open Set Real
noncomputable section
namespace Glass.Interaction12

theorem contact_sharp_base {γ : ℝ} (hg : 1 < γ) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ p ∈ K, ∀ σ : ℝ, ∀ q : ℝ × ℝ × ℝ,
      |σ| ≤ r → ‖q‖ ≤ r →
      ‖signedFan γ (signedWave γ 1 σ p) (q-waveSlot 1 σ)-signedFan γ p q‖ ≤
        C*|σ| * ‖q-waveSlot 1 (waveComponent 1 q)‖ := by
  obtain ⟨r,C,hr,hC,h⟩ := signed_base_transverse hg hK 1
  refine ⟨r,C,hr,hC,?_⟩
  intro p hp σ q hσ hq
  have hh := h p hp σ q hσ hq
  have hz : signedWave γ 1 (waveComponent 1 q-σ) (signedWave γ 1 σ p) = signedWave γ 1 (waveComponent 1 q) p := by
    simp [signedWave] <;> ring
  rw [hz,sub_self,sub_zero] at hh
  exact hh

theorem contact_sharp_target {γ : ℝ} (hg : 1 < γ) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ p ∈ K, ∀ σ : ℝ, ∀ q : ℝ × ℝ × ℝ,
      |σ| ≤ r → ‖q‖ ≤ r →
      ‖signedWave γ 1 σ (signedFan γ p q)-signedFan γ p (q+waveSlot 1 σ)‖ ≤
        C*|σ| * ‖q-waveSlot 1 (waveComponent 1 q)‖ := by
  obtain ⟨r,C,hr,hC,h⟩ := signed_target_transverse hg hK 1
  refine ⟨r,C,hr,hC,?_⟩
  intro p hp σ q hσ hq
  have hh := h p hp σ q hσ hq
  have hz : signedWave γ 1 σ (signedWave γ 1 (waveComponent 1 q) p) = signedWave γ 1 (waveComponent 1 q+σ) p := by
    simp [signedWave] <;> ring
  rw [hz,sub_self,sub_zero] at hh
  exact hh
end Glass.Interaction12
