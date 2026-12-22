import Next.StarContact
import Next.AcousticBox

open Real Set
namespace Glass

/-- A local Riemann solver estimate in log-pressure, velocity and entropy.
The constants are uniform in both entropy values throughout the box. -/
theorem riemann_strength {γ : ℝ} (hg : 1 < γ) (q₀ S₀ : ℝ) :
    ∃ δ K R : ℝ, 0 < δ ∧ 0 < K ∧ 0 < R ∧
    ∀ q₁ v₁ S₁ q₂ v₂ S₂ : ℝ, |q₁-q₀| ≤ 1 → |S₁-S₀| ≤ 1 →
      |q₂-q₀| ≤ 1 → |S₂-S₀| ≤ 1 → |q₁-q₂| + |v₁-v₂| ≤ δ →
      ∃ Q : ℝ, starContact γ q₁ v₁ S₁ q₂ v₂ S₂ Q ∧
        |Q-q₁| ≤ R ∧
        (∀ w, |w-q₁| ≤ R → starContact γ q₁ v₁ S₁ q₂ v₂ S₂ w → w = Q) ∧
        |Q-q₁|+|Q-q₂| ≤ K*(|q₁-q₂|+|v₁-v₂|) ∧
        |Q-q₁|+|Q-q₂|+|starJump γ q₁ S₁ q₂ S₂ Q| ≤
          K*(|q₁-q₂|+|v₁-v₂|+|S₂-S₁|) ∧
        (q₁ = q₂ → v₁ = v₂ → Q = q₁ ∧ starJump γ q₁ S₁ q₂ S₂ Q = S₂-S₁) := by
  obtain ⟨m,M,hm,hM,hbox⟩ := acoustic_box hg q₀ S₀
  obtain ⟨δ,C,R,hδ,hC,hR,H⟩ := local_acoustic hg hm hM
  obtain ⟨D,hD,hb⟩ := jump_box hg
  let K := 1+(1+D)*C
  have hCK : C ≤ K := by unfold K; nlinarith only [mul_pos hD hC]
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨δ,K,R,hδ,hC.trans_le hCK,hR,?_⟩
  intro q₁ v₁ S₁ q₂ v₂ S₂ h₁ hs₁ h₂ hs₂ ha
  obtain ⟨Q,hQ,hr,hq₁,hq₂,hA,hu⟩ := H _ v₁ _ _ v₂ _ (hbox _ _ h₁ hs₁) (hbox _ _ h₂ hs₂) ha
  refine ⟨Q,hQ,hr,hu,hA.trans (mul_le_mul_of_nonneg_right hCK (by positivity)),?_,?_⟩
  · have h := starJump_bound (S₁ := S₁) (S₂ := S₂) hb hq₁ hq₂
    have h₁ := mul_le_mul_of_nonneg_left hA (show 0 ≤ 1+D by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hK (abs_nonneg (S₂-S₁))
    unfold K at h₂ ⊢
    linarith only [h,h₁,h₂,abs_nonneg (q₁-q₂),abs_nonneg (v₁-v₂)]
  · rintro rfl rfl
    have h : starContact γ q₁ v₁ S₁ q₁ v₁ S₂ q₁ :=
      (starContact_iff hg).mpr (by simp [matchPressure,wavePsi_zero hg])
    have he := (hu q₁ (by simpa using hR.le) h).symm
    exact ⟨he,by simp [starJump,he]⟩

end Glass

