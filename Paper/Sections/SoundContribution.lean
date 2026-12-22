import Paper.Sections.AcousticWeight
import Paper.Sections.LogSpeed

/-! §8.3. All three generators in signed logarithmic speed coordinates. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
variable {γ σ V m : ℝ}

theorem sound_generator (hg : 1 < γ) (r s t : ℝ) :
    soundRate γ (gasGenerator γ r s t) = (1-alpha γ)*r-beta γ*s := by
  have h : columnQ γ (gasGenerator γ r s t) = r := columnQ_eq hg rfl
  rw [soundRate,h]
  rfl

theorem sound_acoustic (hg : 1 < γ) (σ m : ℝ) :
    soundRate γ (shockField γ (-σ) m) = σ*acousticWeight γ m := by
  rw [shockField,sound_generator hg]
  unfold acousticWeight shockFieldS
  ring

def SpeedLabel (γ V : ℝ) (R : GasMatrix) : Prop :=
  R = gasGenerator γ 0 (-1) 0 ∨
  ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ m ∈ Icc (0:ℝ) (2*V), R = shockField γ (-σ) m

theorem sound_bound (hg : 1 < γ) (hs : 2*V ≤ 1/2)
    {R : GasMatrix} (hr : SpeedLabel γ V R) : |soundRate γ R| ≤ 1 := by
  rcases hr with rfl|⟨σ,hσ,m,hm,rfl⟩
  · rw [sound_generator hg,mul_zero,zero_sub,mul_neg_one,neg_neg,abs_of_pos (beta_pos hg)]
    linarith [(alpha_bounds hg).1,alpha_add_beta hg]
  · obtain ⟨ha,hb⟩ := (acoustic_weight hg hm hs).1
    rw [sound_acoustic hg,abs_mul,abs_of_nonneg (by linarith : 0 ≤ acousticWeight γ m)]
    rcases hσ with rfl|rfl <;> simpa using hb

variable {ι : Type*} [Fintype ι]

def labelRateSum (γ : ℝ) (q : ι → ℝ → ℝ) (R : ι → GasMatrix) (x : ℝ) :=
  ∑ i, q i x * soundRate γ (R i)

theorem transverse_rate (hg : 1 < γ) (hs : 2*V ≤ 1/2)
    {q : ι → ℝ → ℝ} {R : ι → GasMatrix} (hr : ∀ i, SpeedLabel γ V (R i))
    (hn : ∀ i x, 0 ≤ q i x) (x : ℝ) :
    |labelRateSum γ q R x| ≤ ∑ i, q i x := by
  unfold labelRateSum
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (hn i x)]
  exact mul_le_of_le_one_right (hn i x) (sound_bound hg hs (hr i))

theorem signed_acoustic (hg : 1 < γ) (hσ : σ = 1 ∨ σ = -1)
    (q : ι → ℝ → ℝ) (m : ι → ℝ) (x : ℝ) :
    σ * labelRateSum γ q (fun i => shockField γ (-σ) (m i)) x =
      ∑ i, q i x * acousticWeight γ (m i) := by
  unfold labelRateSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sound_acoustic hg]
  rcases hσ with rfl|rfl <;> ring

end Glass
