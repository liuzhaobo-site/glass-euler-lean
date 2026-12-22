import SignedTransverse12
import SignedSame12
open Real Set
noncomputable section
namespace Glass.Interaction12

theorem signed_sharp_base {γ : ℝ} (hg : 1 < γ) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (i : Fin 3) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ p ∈ K, ∀ σ : ℝ, ∀ q : ℝ × ℝ × ℝ,
      |σ| ≤ r → ‖q‖ ≤ r →
      ‖signedFan γ (signedWave γ i σ p) (q-waveSlot i σ)-signedFan γ p q‖ ≤
        C*|σ| * (‖q-waveSlot i (waveComponent i q)‖+|waveComponent i q| * |waveComponent i q-σ|) := by
  obtain ⟨r,D,hr,hD,hT⟩ := signed_base_transverse hg hK i
  obtain ⟨s,C,hs,hC,hS⟩ := signed_same_family hg hK i
  refine ⟨min r s,D+C,lt_min hr hs,by positivity,?_⟩
  intro p hp σ q hσ hq
  let t := waveComponent i q
  have ht : |t| ≤ ‖q‖ := by simpa [t,waveComponent] using waveComponent_error i q 0
  have h₁ := hT p hp σ q (hσ.trans (min_le_left _ _)) (hq.trans (min_le_left _ _))
  have h₂ := hS p hp σ t (hσ.trans (min_le_right _ _)) (ht.trans (hq.trans (min_le_right _ _)))
  refine (norm_le_norm_sub_add _ _).trans (add_le_add h₁ h₂) |>.trans ?_
  nlinarith [mul_nonneg (mul_nonneg hD.le (abs_nonneg σ)) (mul_nonneg (abs_nonneg t) (abs_nonneg (t-σ))),
    mul_nonneg (mul_nonneg hC.le (abs_nonneg σ)) (norm_nonneg (q-waveSlot i t))]
end Glass.Interaction12
