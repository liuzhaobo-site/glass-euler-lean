import ContactSharp12
import SignedInverseLip12
open Real Set
noncomputable section
namespace Glass.Interaction12

/-- Contact-wave crossing has only transverse error: its same-family
signed connection adds exactly and the physical front coincides. -/
theorem contact_cross_base {γ : ℝ} (hg : 1 < γ) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ p ∈ K, ∀ σ : ℝ, ∀ q q' : ℝ × ℝ × ℝ,
      |σ| ≤ r → ‖q‖ ≤ r → ‖q'‖ ≤ r → spaceWave γ 1 σ p ∈ K →
      signedFan γ (spaceWave γ 1 σ p) q' = signedFan γ p q →
      ‖q'-(q-waveSlot 1 σ)‖ ≤ C*|σ| * ‖q-waveSlot 1 (waveComponent 1 q)‖ := by
  obtain ⟨r,C,hr,hC,hM⟩ := contact_sharp_base hg hK
  obtain ⟨δ,D,hδ,hD,hI⟩ := signed_inverse_lip hg hK
  refine ⟨min r (δ/2),D*C,by positivity,by positivity,?_⟩
  intro p hp σ q q' hσ hq hq' hP he
  simp only [le_min_iff] at hσ hq hq'
  have hp' : ‖q-waveSlot 1 σ‖ ≤ δ := by
    have h := norm_sub_le q (waveSlot 1 σ)
    rw [waveSlot_norm] at h
    exact h.trans (by linarith [hq.2,hσ.2])
  have h := hI (spaceWave γ 1 σ p) hP q' (q-waveSlot 1 σ) (hq'.2.trans (by linarith)) hp'
  rw [he,norm_sub_rev (signedFan γ p q) (signedFan γ (spaceWave γ 1 σ p) (q-waveSlot 1 σ))] at h
  have hm := hM p hp σ q hσ.1 hq.1
  have heq : signedWave γ 1 σ p = spaceWave γ 1 σ p := by simp [signedWave,spaceWave]
  rw [heq] at hm
  exact h.trans ((mul_le_mul_of_nonneg_left hm hD.le).trans_eq (by ring))

theorem contact_cross_target {γ : ℝ} (hg : 1 < γ) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ p ∈ K, ∀ σ : ℝ, ∀ q q' : ℝ × ℝ × ℝ,
      |σ| ≤ r → ‖q‖ ≤ r → ‖q'‖ ≤ r →
      signedFan γ p q' = spaceWave γ 1 σ (signedFan γ p q) →
      ‖q'-(q+waveSlot 1 σ)‖ ≤ C*|σ| * ‖q-waveSlot 1 (waveComponent 1 q)‖ := by
  obtain ⟨r,C,hr,hC,hM⟩ := contact_sharp_target hg hK
  obtain ⟨δ,D,hδ,hD,hI⟩ := signed_inverse_lip hg hK
  refine ⟨min r (δ/2),D*C,by positivity,by positivity,?_⟩
  intro p hp σ q q' hσ hq hq' he
  simp only [le_min_iff] at hσ hq hq'
  have hp' : ‖q+waveSlot 1 σ‖ ≤ δ := by
    have h := norm_add_le q (waveSlot 1 σ)
    rw [waveSlot_norm] at h
    exact h.trans (by linarith [hq.2,hσ.2])
  have h := hI p hp q' (q+waveSlot 1 σ) (hq'.2.trans (by linarith)) hp'
  rw [he] at h
  have hm := hM p hp σ q hσ.1 hq.1
  have heq : signedWave γ 1 σ (signedFan γ p q) = spaceWave γ 1 σ (signedFan γ p q) := by simp [signedWave,spaceWave]
  rw [heq] at hm
  exact h.trans ((mul_le_mul_of_nonneg_left hm hD.le).trans_eq (by ring))
end Glass.Interaction12
