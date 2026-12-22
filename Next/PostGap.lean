import Next.FixedRH
import Next.TiltImprovement
import Next.TraceStrength

/-! §6.2. The reference value and sound-speed margin in conserved coordinates. -/
open Real Set
namespace Glass

variable {γ : ℝ}

theorem post_reference (hg : 1 < γ) :
    transmittedState hg 0 (0,0) (entropy γ (reference γ)) = reference γ := by
  have he := fixedStrength_reference hg 0
  rw [jump_zero,add_zero] at he
  have hp : pressure γ (reference γ) = 1 :=
    pressure_conserved hg (w := triple γ 0 1) (one_pos.trans hg)
  have hu : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  have hs := gasState_surj hg hu
  rw [hp,log_one] at hs
  simp only [transmittedState,fixedVelocity,fixedLogP,he,add_zero,sub_self,zero_div]
  exact hs

theorem post_gap (hg : 1 < γ) {b : ℝ} {u : ℝ × ℝ} {S : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/4)
    (he : fixedStrength hg b u.1 S ∈ Icc (b/2) (2*b)) :
    let U := transmittedState hg b u S
    1 / √(γ * pressure γ U / U 0) < (1-b/32)/chi γ b := by
  dsimp only [transmittedState]
  rw [gasState_pressure hg]
  change 1 / √(γ * exp (fixedLogP hg b u.1 S) / gasTau γ (fixedLogP hg b u.1 S) S) < _
  rw [← acousticC_eq hg]
  have hv := (fixedStrength_iff hg b u.1 S (fixedStrength hg b u.1 S)).mpr rfl
  exact Tilt.improved_gap hg hb hb' ((half_pos hb).trans_le he.1) he.1 he.2 hv
    (by unfold fixedLogP; rw [sub_self]; positivity)

end Glass
