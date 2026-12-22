import SignedWave12
open Real
noncomputable section
namespace Glass.Interaction12

/-- Multiplicative pressure-to-sound-speed factor along the signed
Hugoniot curve, for both signs of the pressure difference. -/
def signedFactor (γ b : ℝ) := exp b*chi γ (-b)/chi γ b

theorem signed_ratio {γ : ℝ} (hg : 1 < γ) (q S b : ℝ) :
    exp (q+b)/acousticC γ (q+b) (S+jump γ b) =
      (exp q/acousticC γ q S)*signedFactor γ b := by
  have hγ : γ ≠ 0 := by linarith
  rw [pressure_div_c hg,pressure_div_c hg]
  unfold gasH signedFactor
  have he : alpha γ*(q+b)+beta γ*(S+jump γ b) =
      alpha γ*q+beta γ*S+(b+log (chi γ (-b)/chi γ b)) := by
    unfold alpha beta jump
    field_simp [hγ]
    ring
  rw [he,exp_add,exp_add b _,exp_log (div_pos (chi_pos hg _) (chi_pos hg _))]
  ring

theorem signedPsi_reverse {γ : ℝ} (hg : 1 < γ) (b : ℝ) :
    signedFactor γ b*signedPsi γ (-b) = -signedPsi γ b := by
  unfold signedFactor signedPsi
  have he : exp b*exp (-b) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  field_simp [(chi_pos hg b).ne',(chi_pos hg (-b)).ne']
  nlinarith only [he]

theorem signedFactor_reverse {γ : ℝ} (hg : 1 < γ) (b : ℝ) :
    signedFactor γ b*signedFactor γ (-b) = 1 := by
  unfold signedFactor
  rw [neg_neg]
  have he : exp b*exp (-b) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  field_simp [(chi_pos hg b).ne',(chi_pos hg (-b)).ne']
  nlinarith only [he]

theorem signedWave_inverse {γ : ℝ} (hg : 1 < γ) (i : Fin 3) (σ : ℝ) (p : ℝ × ℝ × ℝ) :
    signedWave γ i (-σ) (signedWave γ i σ p) = p := by
  fin_cases i
  · change signedWave γ 0 (-σ) (signedWave γ 0 σ p) = p
    simp only [signedWave,ite_true,neg_neg]
    apply Prod.ext
    · ring
    apply Prod.ext
    · have h := signed_ratio hg p.1 p.2.2 (-σ)
      rw [← sub_eq_add_neg] at h
      rw [h,mul_assoc,show signedFactor γ (-σ)*signedPsi γ σ = -signedPsi γ (-σ) from by
        simpa using signedPsi_reverse hg (-σ)]
      ring
    · rw [jump_neg hg]
      ring
  · change signedWave γ 1 (-σ) (signedWave γ 1 σ p) = p
    simp [signedWave]
  · change signedWave γ 2 (-σ) (signedWave γ 2 σ p) = p
    simp only [signedWave,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,ite_false,neg_neg]
    apply Prod.ext
    · ring
    apply Prod.ext
    · have he : p.2.2-jump γ (-σ)-jump γ σ = p.2.2 := by rw [jump_neg hg]; ring
      have hq : p.1+σ+-σ = p.1 := by ring
      rw [he,hq]
      have h := signed_ratio hg p.1 p.2.2 σ
      rw [jump_neg hg σ,sub_neg_eq_add]
      rw [h,mul_assoc,signedPsi_reverse hg σ]
      ring
    · rw [jump_neg hg]
      ring
end Glass.Interaction12
