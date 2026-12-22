import SignedSharpTarget12
import SignedInverseLip12
import SignedFront12
import SharpAbsorb12
open Real Set
noncomputable section
namespace Glass.Interaction12

theorem signed_target_cross_sharp {γ : ℝ} (hg : 1 < γ) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (i : Fin 3) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ p ∈ K, ∀ σ δ v : ℝ, ∀ q q' : ℝ × ℝ × ℝ,
      0 ≤ δ → |σ| ≤ r → ‖q‖ ≤ r → ‖q'‖ ≤ r →
      FrontAccuracy γ δ K (signedFan γ p q) i σ v →
      signedFan γ p q' = spaceWave γ i σ (signedFan γ p q) →
      ‖q'-(q+waveSlot i σ)‖ ≤ C*|σ| * (‖q-waveSlot i (waveComponent i q)‖+
        |waveComponent i q| * |waveComponent i q'|+δ) := by
  obtain ⟨r₁,C₁,hr₁,hC₁,hM⟩ := signed_sharp_target hg hK i
  obtain ⟨r₂,C₂,hr₂,hC₂,hR⟩ := signed_front_residual hg hK i
  obtain ⟨ρ,D,hρ,hD,hI⟩ := signed_inverse_lip hg hK
  let R := min (min r₁ r₂) (min (ρ/2) (min 1 (1/(2*D*C₁))))
  refine ⟨R,2*D*(C₁+C₂+1),by unfold R; positivity,by positivity,?_⟩
  intro p hp σ δ v q q' hd hσ hq hq' ha he
  simp only [R,le_min_iff] at hσ hq hq'
  let P := q+waveSlot i σ
  let t := waveComponent i q
  let t' := waveComponent i q'
  let A := ‖q'-P‖
  let U := ‖q-waveSlot i t‖
  have hP : ‖P‖ ≤ ρ := by
    have h := norm_add_le q (waveSlot i σ)
    rw [waveSlot_norm] at h
    exact h.trans (by linarith [hσ.2.1,hq.2.1])
  have hq'ρ : ‖q'‖ ≤ ρ := hq'.2.1.trans (by linarith)
  have hB := hI p hp q' P hq'ρ hP
  rw [he] at hB
  have hm := hM p hp σ q hσ.1.1 hq.1.1
  have hr := hR (signedFan γ p q) σ δ v hd hσ.1.2 ha
  rw [norm_sub_rev] at hr
  have hbase := (norm_sub_le_norm_sub_add_norm_sub (spaceWave γ i σ (signedFan γ p q))
    (signedWave γ i σ (signedFan γ p q)) (signedFan γ p P)).trans (add_le_add hr hm)
  have hcomp : waveComponent i P = t+σ := by fin_cases i <;> simp [P,t,waveSlot,waveComponent]
  have ht' : |t+σ| ≤ |t'|+A := by
    have h := waveComponent_error i q' P
    rw [hcomp,abs_sub_comm] at h
    have hh := abs_sub_le (t+σ) t' 0
    simp only [sub_zero] at hh
    exact hh.trans (by unfold A t'; linarith)
  have hA : A ≤ D*(C₁*|σ| * (U+|t| * (|t'|+A))+C₂*δ*|σ|) := by
    refine hB.trans ((mul_le_mul_of_nonneg_left hbase hD.le).trans (mul_le_mul_of_nonneg_left ?_ hD.le))
    change C₂*δ*|σ|+C₁*|σ| * (U+|t| * |t+σ|) ≤ _
    have hh := mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left ht' (abs_nonneg t)) U)
      (show 0 ≤ C₁*|σ| by positivity)
    linarith only [hh]
  have ht : |t| ≤ 1 := by
    have h := waveComponent_error i q 0
    have h' : |t| ≤ ‖q‖ := by simpa [t,waveComponent] using h
    exact h'.trans hq.2.2.1
  have hsmall : D*C₁*|σ| * |t| ≤ 1/2 := by
    have h := (le_div_iff₀ (show 0 < 2*D*C₁ by positivity)).mp hσ.2.2.2
    exact (mul_le_of_le_one_right (by positivity) ht).trans (by nlinarith only [h])
  exact sharp_absorb (by positivity) hD.le hC₁.le hC₂.le (abs_nonneg σ) (abs_nonneg t) (abs_nonneg t')
    (norm_nonneg _) hd hsmall hA
end Glass.Interaction12
