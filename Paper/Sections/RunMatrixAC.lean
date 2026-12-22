import Paper.Sections.TimeReconstruction

/-! Recover the time regularity for the reconstructed matrices
using only the variation of the spatial coefficients. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

open scoped NNReal
theorem run_matrix_ac {γ H : ℝ} (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {n : ℕ} {F : TrialRun ι κ ν α n H}, F.Valid γ (reference γ) c b →
      (∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      MixVariation H (bandsQ F.a F.d F.k) F.R →
      (∃ J : ℝ≥0, ∀ x, LipschitzOnWith J (fun t => trialZ γ F.U t x) (Icc 0 H)) ∧
      ∀ x, AbsolutelyContinuousOnInterval (fun t => trialZ γ F.U t x) 0 H := by
  obtain ⟨η,_,hη,_,hr⟩ := run_system hg hH
  obtain ⟨δ,hδ,hz⟩ := trial_matrix_small hg hH (reference γ) one_pos
  obtain ⟨K,hK,hk⟩ := label_bounds hg
  refine ⟨min η (min (δ/11) (min (1/44) (1/(44*K)))),by positivity,?_⟩
  intro b hb c hc ι κ ν α _ _ _ n F hf hv hm
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb.2
  obtain ⟨h₃,h₄'⟩ := le_min_iff.mp h₂
  obtain ⟨h₄,h₅⟩ := le_min_iff.mp h₄'
  have hk' := (le_div_iff₀ (by positivity : 0 < 44*K)).mp h₅
  have hs := (hr b ⟨hb.1,h₁⟩ c hc hf hv).1
  have hV : 0 ≤ 11*b := mul_nonneg (by norm_num) hb.1.le
  have hsmall := hz (11*b) ⟨hV,by linarith only [h₃]⟩ hs
  let P := stateMatrix γ (reference γ)
  have hbound (t) (ht : t ∈ Icc 0 H) (x) : ‖trialZ γ F.U t x‖ ≤ 1+‖P‖ := by
    exact (norm_le_norm_sub_add (trialZ γ F.U t x) P).trans
      (add_le_add_left (hsmall t ht x) _)
  obtain ⟨J,hJ⟩ := hs.time_lipschitz hV (by linarith only [h₄]) hK
    (by linarith only [hk']) (fun M h => (hk M h).1) (by positivity : 0 ≤ 1+‖P‖) hbound hm
  refine ⟨⟨J,hJ⟩,?_⟩
  intro x
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := J)
  rw [uIcc_of_le hH]
  exact hJ x

end Glass
