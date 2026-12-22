import Paper.Sections.SoundContribution

/-! Signed logarithmic difference after cancellation of transverse
mass in the left envelope. For d use b = a (no envelope correction).
For a use a and b as the two edges of the left envelope. -/
noncomputable section
open Set MeasureTheory Real
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {ι κ : Type} [Fintype ι] [Fintype κ] {γ σ V a b d : ℝ}

def logSound (γ : ℝ) (u : State) :=
  log (acousticC γ (log (pressure γ u)) (entropy γ u))

def speedMix (γ σ : ℝ) (q : ι → ℝ → ℝ) (m : ι → ℝ) (w : κ → ℝ → ℝ)
    (R : κ → GasMatrix) (x : ℝ) :=
  mixR (fun i => q i x) (fun i => shockField γ (-σ) (m i)) + mixR (fun i => w i x) R

theorem signed_sound_split (hg : 1 < γ) (hσ : σ = 1 ∨ σ = -1)
    (q : ι → ℝ → ℝ) (m : ι → ℝ) (w : κ → ℝ → ℝ) (R : κ → GasMatrix) (x : ℝ) :
    σ * soundRate γ (speedMix γ σ q m w R x) =
      (∑ i, q i x * acousticWeight γ (m i)) + σ*labelRateSum γ w R x := by
  have he (A B : GasMatrix) : soundRate γ (A+B) = soundRate γ A + soundRate γ B := by
    simp only [soundRate,columnQ,Matrix.add_apply]
    ring
  rw [speedMix,he,mul_add,soundRate_mix,soundRate_mix,← signed_acoustic hg hσ q m x]
  rfl

theorem sound_gap (hg : 1 < γ) (hσ : σ = 1 ∨ σ = -1)
    (hab : a ≤ b) (hbd : b ≤ d) (hs : 2*V ≤ 1/2)
    {q : ι → ℝ → ℝ} {m : ι → ℝ} {w : κ → ℝ → ℝ} {R : κ → GasMatrix}
    (hm : ∀ i, m i ∈ Icc (0:ℝ) (2*V)) (hr : ∀ i, SpeedLabel γ V (R i))
    (hq : ∀ i, Continuous (q i)) (hw : ∀ i, Continuous (w i))
    (hi : ∀ i, Integrable (q i)) (hn : ∀ i x, 0 ≤ q i x) (hp : ∀ i x, 0 ≤ w i x)
    {U : Profile} (hz : ∀ x, HasDerivAt (fun y => stateMatrix γ (U y))
      (stateMatrix γ (U x)*speedMix γ σ q m w R x) x) :
    (∑ i, ∫ x in a..d, q i x)/2 - (∫ x in b..d, ∑ i, w i x) ≤
      σ * (logSound γ (U d) - logSound γ (U a) - ∫ x in a..b, labelRateSum γ w R x) := by
  have hc : Continuous (speedMix γ σ q m w R) :=
    (continuous_finsetSum _ (fun i _ => (hq i).smul continuous_const)).add
      (continuous_finsetSum _ (fun i _ => (hw i).smul continuous_const))
  have eq := log_sound_integral (U := U) hg (fun _ => rfl) hz hc a d
  have hA : Continuous (fun x => ∑ i, q i x * acousticWeight γ (m i)) :=
    continuous_finsetSum _ (fun i _ => (hq i).mul continuous_const)
  have hB : Continuous (labelRateSum γ w R) :=
    continuous_finsetSum _ (fun i _ => (hw i).mul continuous_const)
  have ht : -(∫ x in b..d, ∑ i, w i x) ≤ ∫ x in b..d, σ*labelRateSum γ w R x := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_mono_on hbd
      ((continuous_finsetSum _ (fun i _ => hw i)).neg.intervalIntegrable _ _)
      ((continuous_const.mul hB).intervalIntegrable _ _)
    intro x _
    obtain ⟨hl,hu⟩ := abs_le.mp (transverse_rate hg hs hr hp x)
    change -(∑ i, w i x) ≤ σ * labelRateSum γ w R x
    rcases hσ with rfl|rfl <;> linarith only [hl,hu]
  have ha : (∑ i, ∫ x in a..d, q i x)/2 ≤ ∫ x in a..d, ∑ i, q i x * acousticWeight γ (m i) := by
    simp_rw [intervalIntegral.integral_of_le (hab.trans hbd)]
    exact (acoustic_intervening (J := Ioc a d) hg hm hs hi hn).1
  have hbc : Continuous (fun x => σ * labelRateSum γ w R x) := continuous_const.mul hB
  unfold logSound
  rw [eq,mul_sub,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  simp_rw [signed_sound_split hg hσ]
  rw [intervalIntegral.integral_add (hA.intervalIntegrable _ _) (hbc.intervalIntegrable _ _)]
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hbc.intervalIntegrable a b (μ := volume)) (hbc.intervalIntegrable b d)
  linarith only [ha,ht,hsum]

end Glass
