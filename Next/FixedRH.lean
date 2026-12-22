import Paper.Sections.PrincipalFlux
import Paper.Sections.Inverse

/-! The trace map at the fixed incident speed and its pullback to the
incoming state. Both directions use the same outgoing entropy. -/
noncomputable section
open Real
namespace Glass

variable {γ : ℝ}

def incidentState (hg : 1 < γ) (b : ℝ) (u : ℝ × ℝ) (S : ℝ) :=
  gasState γ u.1 u.2 (incidentEntropy hg b u.1 S)

def transmittedState (hg : 1 < γ) (b : ℝ) (u : ℝ × ℝ) (S : ℝ) :=
  gasState γ (fixedLogP hg b u.1 S) (fixedVelocity hg b u.1 u.2 S) S

theorem fixed_rh (hg : 1 < γ) (b : ℝ) (u : ℝ × ℝ) (S : ℝ) :
    let U := incidentState hg b u S
    let V := transmittedState hg b u S
    flux γ V - flux γ U = (-chi γ b) • (V-U) := by
  obtain ⟨hs,hS⟩ := (incidentEntropy_iff hg b u.1 S (fixedStrength hg b u.1 S)
    (incidentEntropy hg b u.1 S)).mpr ⟨rfl,rfl⟩
  have h := signed_gas_rh hg (ε := -1) (.inl rfl) u.1 u.2
    (incidentEntropy hg b u.1 S) (fixedStrength hg b u.1 S)
  simp only [neg_mul,one_mul,hs,hS,div_neg] at h
  simpa only [incidentState,transmittedState,fixedVelocity,fixedLogP,sub_eq_add_neg] using h

def normalFlux (γ b : ℝ) (w : State) := flux γ w + chi γ b • w

theorem normal_fixed (hg : 1 < γ) (b : ℝ) (u : ℝ × ℝ) (S : ℝ) :
    normalFlux γ b (transmittedState hg b u S) =
      normalFlux γ b (incidentState hg b u S) := by
  have h := fixed_rh hg b u S
  dsimp only at h
  rw [neg_smul,smul_sub] at h
  unfold normalFlux
  rw [neg_sub] at h
  rw [sub_eq_iff_eq_add.mp h]
  abel

theorem fixed_production (hg : 1 < γ) (b : ℝ) (u : ℝ × ℝ) (S : ℝ)
    (hd : 0 < fixedStrength hg b u.1 S) :
    0 < chi γ b * (entropy γ (transmittedState hg b u S) - entropy γ (incidentState hg b u S)) := by
  have hs := (incidentEntropy_iff hg b u.1 S (fixedStrength hg b u.1 S)
    (incidentEntropy hg b u.1 S)).mpr ⟨rfl,rfl⟩
  rw [transmittedState,incidentState,gasState_entropy hg,gasState_entropy hg]
  exact mul_pos (chi_pos hg _) (by linarith only [hs.2,jump_pos hg hd])

end Glass
