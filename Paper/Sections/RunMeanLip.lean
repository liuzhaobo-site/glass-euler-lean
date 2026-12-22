import Paper.Sections.RunSystem
import Paper.Sections.MeanDrift

/-! §8. The mean path is Lipschitz even across cuts and launches.
The speed bound uses the spatial L¹ norm of the mixing flux. -/
open MeasureTheory Filter Set
open scoped Matrix.Norms.Operator NNReal
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem TrialSystem.mean_lipschitz {γ H B K V D : ℝ} {p : State}
    {ι : Type} [Fintype ι] {U : Path} {A : ℝ → GasMatrix}
    {q : ℝ → ι → ℝ → ℝ} {v : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}
    (sys : TrialSystem γ H V D p U A q v R)
    (hv : 0 ≤ V) (hs : 2*V ≤ 1/2) (hK : 0 < K)
    (hb : ∀ M, LabelField γ M → ‖M‖ ≤ K) (hB : 0 ≤ B)
    (hz : ∀ t ∈ Icc 0 H, ∀ x, ‖trialZ γ U t x‖ ≤ B) :
    LipschitzOnWith ⟨B*(4*K*V), by positivity⟩ A (Icc 0 H) := by
  have hd : ∀ᵐ t ∂volume.restrict (Icc 0 H), ‖deriv A t‖ ≤ B*(4*K*V) := by
    filter_upwards [sys.evolution,ae_restrict_mem measurableSet_Icc] with t he ht
    rw [he,norm_neg]
    obtain ⟨hf,hi,hm⟩ := mixPhi_integral (q t) (v t) (R t) (fun i => (sys.density t ht i).1)
      (fun i => (sys.density t ht i).2.1) (fun i => (sys.density t ht i).2.2)
      (sys.speed t ht) hK (sys.fields hs hb t ht) (sys.mass t ht)
    have hc : Continuous (trialZ γ U t) := continuous_iff_continuousAt.mpr
      fun x => (sys.spatial t ht x).continuousAt
    exact mean_flux_bound hB hc hf (hz t ht) hi hm
  have hinc (s t : ℝ) (hs : s ∈ Icc 0 H) (ht : t ∈ Icc 0 H) (hst : s ≤ t) :
      ‖A t - A s‖ ≤ B*(4*K*V)*(t-s) := by
    have hsub : Icc s t ⊆ Icc 0 H := Icc_subset_Icc hs.1 ht.2
    have hac : AbsolutelyContinuousOnInterval A s t := by
      apply sys.ac.mono
      rw [uIcc_of_le hst,uIcc_of_le (hs.1.trans hs.2)]
      exact hsub
    exact ac_drift hst hac (ae_restrict_of_ae_restrict_of_subset hsub hd)
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht s hs'
  rcases le_total s t with h|h
  · rw [dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hinc s t hs' ht h
  · rw [dist_comm,dist_comm t s,dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hinc t s ht hs' h

theorem run_mean_lip {γ H : ℝ} (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {n : ℕ} {F : TrialRun ι κ ν α n H}, F.Valid γ (reference γ) c b →
      (∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      ∃ K : ℝ≥0, LipschitzOnWith K F.A (Icc 0 H) := by
  obtain ⟨η,_,hη,_,hr⟩ := run_system hg hH
  obtain ⟨δ,hδ,hz⟩ := trial_matrix_small hg hH (reference γ) one_pos
  obtain ⟨K,hK,hk⟩ := label_bounds hg
  refine ⟨min η (min (δ/11) (1/44)),by positivity,?_⟩
  intro b hb c hc ι κ ν α _ _ _ n F hf hv
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb.2
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  have hs := (hr b ⟨hb.1,h₁⟩ c hc hf hv).1
  have hV : 0 ≤ 11*b := mul_nonneg (by norm_num) hb.1.le
  have hsmall := hz (11*b) ⟨hV,by linarith only [h₃]⟩ hs
  let P := stateMatrix γ (reference γ)
  have hbound (t) (ht : t ∈ Icc 0 H) (x) : ‖trialZ γ F.U t x‖ ≤ 1+‖P‖ := by
    exact (norm_le_norm_sub_add (trialZ γ F.U t x) P).trans
      (add_le_add_left (hsmall t ht x) _)
  exact ⟨_,hs.mean_lipschitz hV (by linarith only [h₄]) hK
    (fun M h => (hk M h).1) (by positivity : 0 ≤ 1+‖P‖) hbound⟩

end Glass
