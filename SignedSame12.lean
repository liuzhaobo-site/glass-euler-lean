import SignedSmooth12
import SignedInverse12
import TripleZero12
open Real Set
noncomputable section
namespace Glass.Interaction12

theorem signed_same_family {γ : ℝ} (hg : 1 < γ) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (i : Fin 3) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ p ∈ K, ∀ σ τ : ℝ, |σ| ≤ r → |τ| ≤ r →
      ‖signedWave γ i (τ-σ) (signedWave γ i σ p)-signedWave γ i τ p‖ ≤ C*|σ| * |τ| * |τ-σ| := by
  let E := ℝ × ℝ × ℝ
  let F (z : (ℝ × ℝ) × E) := signedWave γ i (z.1.2-z.1.1) (signedWave γ i z.1.1 z.2)-signedWave γ i z.1.2 z.2
  have hs : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × E => z.1.1) := by fun_prop
  have ht : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × E => z.1.2) := by fun_prop
  have hp : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × E => z.2) := contDiff_snd
  have hw := (signedWave_C3 hg i).comp (hs.prodMk hp)
  have hF : ContDiff ℝ 3 F := ((signedWave_C3 hg i).comp ((ht.sub hs).prodMk hw)).sub
    ((signedWave_C3 hg i).comp (ht.prodMk hp))
  have h₀ : ∀ p ∈ K, ∀ t : ℝ, F ((0,t),p) = 0 := by intro p _ t; simp [F,signedWave_zero]
  have h₁ : ∀ p ∈ K, ∀ s : ℝ, F ((s,0),p) = 0 := by intro p _ s; simp [F,signedWave_zero,signedWave_inverse hg]
  have hd : ∀ p ∈ K, ∀ s : ℝ, F ((s,s),p) = 0 := by intro p _ s; simp [F,signedWave_zero]
  exact triple_zero_mixed hK hF h₀ h₁ hd
end Glass.Interaction12
