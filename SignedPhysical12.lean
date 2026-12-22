import SignedWave12
import Next.MixedWave
open Real Set
noncomputable section
namespace Glass.Interaction12

/-- The signed Hugoniot chart agrees exactly with compressive physical
fronts. Its quadratic discrepancy on a discretized rarefaction is
bounded by the front mesh times its strength. -/
theorem signed_physical_error {γ : ℝ} (hg : 1 < γ) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (i : Fin 3) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ p ∈ K, ∀ s : ℝ, |s| ≤ r →
      ‖signedWave γ i s p-spaceWave γ i s p‖ ≤ C*|s|^2 := by
  let E := ℝ × ℝ × ℝ
  let F (z : (ℝ × ℝ) × E) := signedWave γ i (z.1.1+z.1.2) z.2-spaceWave γ i (z.1.1+z.1.2) z.2
  have hc : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × E => (z.1.1+z.1.2,z.2)) := by fun_prop
  have hF : ContDiff ℝ 2 F := ((signedWave_reg hg i).sub (spaceWave_smooth hg i)).comp hc
  obtain ⟨r,C,hr,hC,h⟩ := mixed_wave_compact hK (F := F) (fun _ _ => hF.contDiffAt)
  refine ⟨r,C,hr,hC,?_⟩
  intro p hp s hs
  by_cases hneg : s ≤ 0
  · rw [signedWave_compression hneg,sub_self,norm_zero]
    positivity
  have hp' : 0 ≤ s := le_of_not_ge hneg
  have ha := h p hp s (-s) hs (by rwa [abs_neg])
  have he : F ((s,-s),p) = 0 := by simp [F,signedWave_zero,spaceWave_zero hg]
  have he₀ : F ((0,0),p) = 0 := by simp [F,signedWave_zero,spaceWave_zero hg]
  have he₁ : F ((0,-s),p) = 0 := by simp [F,signedWave_compression (neg_nonpos.mpr hp')]
  rw [he,he₀,he₁,sub_zero,add_zero,zero_sub,norm_neg,abs_neg] at ha
  simp only [F,add_zero] at ha
  simpa [pow_two,mul_assoc] using ha
end Glass.Interaction12
