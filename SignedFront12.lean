import SignedPhysical12
import Next.PhysicalLoss
open Set Real
noncomputable section
namespace Glass.Interaction12

theorem signed_front_residual {γ : ℝ} (hg : 1 < γ) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (i : Fin 3) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ p : ℝ × ℝ × ℝ, ∀ σ δ v : ℝ,
      0 ≤ δ → |σ| ≤ r → FrontAccuracy γ δ K p i σ v →
      ‖signedWave γ i σ p-spaceWave γ i σ p‖ ≤ C*δ*|σ| := by
  obtain ⟨r,C,hr,hC,h⟩ := signed_physical_error hg hK i
  refine ⟨r,C,hr,hC,?_⟩
  intro p σ δ v hd hσ ha
  by_cases hs : σ ≤ 0
  · rw [signedWave_compression hs,sub_self,norm_zero]
    positivity
  by_cases hi : i = 1
  · simp [hi,signedWave,spaceWave]
    positivity
  have hpos : 0 < σ := lt_of_not_ge hs
  have hδ : σ ≤ δ := by
    have h' := ha.2.2.2
    rw [ite_eq_right (not_or.mpr ⟨hs,hi⟩)] at h'
    exact h'.1
  refine (h p ha.1 σ hσ).trans ?_
  rw [pow_two,abs_of_pos hpos]
  exact (mul_assoc C σ σ).symm.le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hC.le) hpos.le)
end Glass.Interaction12
