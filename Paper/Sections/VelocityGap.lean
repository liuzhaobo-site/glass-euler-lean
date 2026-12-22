import Paper.Sections.SoundGap
import Paper.Sections.EndpointSpeed

/-! §8.3 velocity comparison including principal and ordinary endpoints. -/
noncomputable section
open Set MeasureTheory Real
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {ι κ : Type} [Fintype ι] [Fintype κ] {γ σ V a b d : ℝ}

def waveModulus (γ σ : ℝ) (u : State) (m e : ℝ) :=
  acousticC γ (log (pressure γ u)) (entropy γ u) * chi γ (σ*m) * exp (-e)

theorem waveModulus_pos (hg : 1 < γ) (σ : ℝ) (u : State) (m e : ℝ) :
    0 < waveModulus γ σ u m e :=
  mul_pos (mul_pos (acousticC_pos hg _ _) (chi_pos hg _)) (exp_pos _)

theorem wave_log (hg : 1 < γ) (σ : ℝ) (u : State) (m e : ℝ) :
    σ * log (waveModulus γ σ u m e) = σ * (logSound γ u - e) + kick γ σ m := by
  have ha := acousticC_pos hg (log (pressure γ u)) (entropy γ u)
  have hb := chi_pos hg (σ*m)
  rw [waveModulus,log_mul (mul_pos ha hb).ne' (exp_pos _).ne',
    log_mul ha.ne' hb.ne',log_exp,logSound,kick]
  ring

theorem velocity_gap (hg : 1 < γ) (hσ : σ = 1 ∨ σ = -1)
    (hab : a ≤ b) (hbd : b ≤ d) (hs : 2*V ≤ 1/2)
    {q : ι → ℝ → ℝ} {m : ι → ℝ} {w : κ → ℝ → ℝ} {R : κ → GasMatrix}
    (hm : ∀ i, m i ∈ Icc (0:ℝ) (2*V)) (hr : ∀ i, SpeedLabel γ V (R i))
    (hq : ∀ i, Continuous (q i)) (hw : ∀ i, Continuous (w i))
    (hi : ∀ i, Integrable (q i)) (hn : ∀ i x, 0 ≤ q i x) (hp : ∀ i x, 0 ≤ w i x)
    {U : Profile} (hz : ∀ x, HasDerivAt (fun y => stateMatrix γ (U y))
      (stateMatrix γ (U x)*speedMix γ σ q m w R x) x)
    {M N E G : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hmass : M ≤ ∑ i, ∫ x in a..d, q i x)
    (hcut : G-E = ∫ x in a..b, labelRateSum γ w R x)
    (hl : waveModulus γ σ (U a) M E ≤ 3/2) (hr' : waveModulus γ σ (U d) N G ≤ 3/2) :
    -(3/2)*(∫ x in b..d, ∑ i, w i x) ≤
      σ*waveModulus γ σ (U d) N G - σ*waveModulus γ σ (U a) M E := by
  rw [← mul_sub]
  apply signed_speed_lower hσ (waveModulus_pos hg _ _ _ _) (waveModulus_pos hg _ _ _ _) hl hr'
  · exact intervalIntegral.integral_nonneg_of_forall hbd
      (fun x => Finset.sum_nonneg (fun i _ => hp i x))
  rw [mul_sub,wave_log hg,wave_log hg]
  have h := sound_gap hg hσ hab hbd hs hm hr hq hw hi hn hp hz
  rw [← hcut] at h
  linarith only [h,hmass,(kick_bounds hg hσ hM).2,(kick_bounds hg hσ hN).1]

end Glass
