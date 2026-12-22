import Paper.Sections.ConservedTrialDrift

/-! The two terms of (9.5) replace both the time modulus and the
entropy residual in the compactness argument. -/
open Set MeasureTheory Filter Metric
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

/-- Scale η represents √ω + M², with the constant absorbing V. -/
def StrongTrial (γ H V J A₀ η : ℝ) (D : Test → ℝ) (p : State) (U : Path) : Prop :=
  StripMeasurable 1 H U ∧
  (∀ i : Fin 3, ∀ φ : Test, IsTest 1 H φ →
    |weak 1 H U (fun u => u i) (fun u => -(flux γ u i)) φ| ≤ D φ * η) ∧
  ∃ (ι : Type) (inst : Fintype ι) (A : ℝ → GasMatrix) (q : ℝ → ι → ℝ → ℝ)
    (c : ℝ → ι → ℝ) (R : ℝ → ι → GasMatrix),
    TrialSystem γ H V J p U A q c R ∧ TrialSigns γ c R H ∧
    (∀ᵐ x ∂dx 1, AbsolutelyContinuousOnInterval (fun t => trialZ γ U t x) 0 H) ∧
    IntegrableOn (fun z => ‖trialPhi q c R z.1 z.2‖) (strip 1 H) ∧
    IntegrableOn (fun z => ‖compatError (trialZ γ U) (trialPhi q c R) z.1 z.2‖) (strip 1 H) ∧
    (∫ z in strip 1 H, ‖compatError (trialZ γ U) (trialPhi q c R) z.1 z.2‖) ≤ A₀ * η

variable {γ H V J A₀ ρ : ℝ} {p : State}

theorem trial_estimate_of_strong (hg : 1 < γ) (hH : 0 ≤ H)
    (hp : Physical γ p) (J : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V ∈ Icc (0:ℝ) δ, ∀ A₀ : ℝ, ∀ D : Test → ℝ,
    ∃ M : ℝ, ∃ G : Test → ℝ, ∀ η : ℝ, 0 ≤ η → ∀ U : Path,
    StrongTrial γ H V J A₀ η D p U →
    IntegrableOn (fun z => entropy γ (U z.1 z.2)) (strip 1 H) →
    TrialEstimate γ H M η G U := by
  obtain ⟨δ,C,hδ,hC,hmod⟩ := conserved_trial_drift (J := J) hg hp hH
  have htest (φ : Test) : ∃ B : ℝ, 0 ≤ B ∧ (IsTest 1 H φ → ∀ z, φ z ≤ B) := by
    by_cases h : IsTest 1 H φ
    · obtain ⟨B,hB⟩ := h.2.1.exists_bound_of_continuous h.1.continuous
      exact ⟨|B|,abs_nonneg _,fun _ z => (le_abs_self _).trans
        (by rw [← Real.norm_eq_abs]; exact (hB z).trans (le_abs_self _))⟩
    · exact ⟨0,le_rfl,fun ht => (h ht).elim⟩
  choose B hB hφ using htest
  refine ⟨δ,hδ,?_⟩
  intro V hv A₀ D
  let M := max (C*V) (C*A₀)
  let G := fun φ => max (D φ) (B φ * A₀)
  refine ⟨M,G,?_⟩
  rintro η hη U ⟨hu,hw,ι,inst,A,q,c,R,sys,hs,ha,hi,he,herr⟩ hint
  refine ⟨hu,?_,?_,?_⟩
  · intro s hs t ht
    refine (hmod V hv sys ha hi he s hs t ht).trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)) ?_)
    refine (mul_le_mul_of_nonneg_left herr hC.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hη
  · intro i φ ht
    exact (hw i φ ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hη)
  · intro φ ht hn
    refine le_trans ?_ (trial_entropy_weak hg hH sys hs ha hint he ht hn (hφ φ ht))
    apply neg_le_neg
    refine (mul_le_mul_of_nonneg_left herr (hB φ)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hη

end Glass
