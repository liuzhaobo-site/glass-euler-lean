import Paper.Sections.UnitTest
import Paper.Sections.TrialWeakBound
import Paper.Sections.StrongTrial

/-! §9.3. Only the signed transport integral has to be estimated by
freezing and cancellation. Its test bounds can be given at unit scale. -/
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V J : ℝ} {p : State} {U : Path} {ι : Type} [Fintype ι]
    {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ} {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}

def TrialPairings (γ H : ℝ) (U : Path) (q : ℝ → ι → ℝ → ℝ) (c : ℝ → ι → ℝ)
    (R : ℝ → ι → GasMatrix) : Prop :=
  ∀ i : Fin 3, IntegrableOn (fun z => trialDefect γ U q c R z i) (strip 1 H) ∧
    IntegrableOn (fun z => deriv (fun y => flux γ (U z.1 y) i) z.2) (strip 1 H) ∧
    IntegrableOn (fun z => trialTransport γ U q c R z i) (strip 1 H)

theorem strong_of_transport (hg : 1 < γ) (hH : 0 ≤ H) (p : State) :
    ∃ r : ℝ, 0 < r ∧ ∀ J V A₀ : ℝ, ∃ D : Test → ℝ,
    ∀ {ι : Type} [Fintype ι] {U : Path} {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ}
      {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix} {ρ η : ℝ},
    TrialSystem γ H V J p U A q c R → TrialSigns γ c R H →
    0 < ρ → Metric.closedBall p ρ ⊆ {u | Physical γ u} →
    Budget 1 H p ρ U → StripMeasurable 1 H U →
    (∀ᵐ x ∂dx 1, AbsolutelyContinuousOnInterval (fun t => trialZ γ U t x) 0 H) →
    (∀ᵐ z ∂volume.restrict (strip 1 H), ‖trialZ γ U z.1 z.2-stateMatrix γ p‖ ≤ r) →
    IntegrableOn (fun z => ‖trialPhi q c R z.1 z.2‖) (strip 1 H) →
    IntegrableOn (fun z => ‖compatError (trialZ γ U) (trialPhi q c R) z.1 z.2‖) (strip 1 H) →
    TrialPairings γ H U q c R →
    (∫ z in strip 1 H, ‖compatError (trialZ γ U) (trialPhi q c R) z.1 z.2‖) ≤ A₀ * η →
    (∀ i : Fin 3, ∀ φ : Test, UnitTest 1 H φ →
      |∫ z in strip 1 H, trialTransport γ U q c R z i * φ z| ≤ A₀ * η) →
    StrongTrial γ H V J A₀ η D p U := by
  obtain ⟨r,C,hr,hC,hb⟩ := trial_weak_bound hg hH p
  obtain ⟨d,hd,h⟩ := test_from_unit 1 H
  refine ⟨r,hr,?_⟩
  intro J V A₀
  refine ⟨fun φ => (d φ*C + d φ)*A₀,?_⟩
  intro ι inst U A q c R ρ η sys hs hρ hp hbud hm ha hz hi he hD herr htrans
  refine ⟨hm,?_,ι,inst,A,q,c,R,sys,hs,ha,hi,he,herr⟩
  intro i φ hφ
  have hu := strip_ball hρ hm hbud.2
  let l : State →L[ℝ] ℝ := EuclideanSpace.proj i
  have hf := bounded_state_integral hm hu l.continuous.measurable l.continuous.continuousOn
  have hg' := bounded_state_integral hm hu (l.continuous.measurable.comp (flux_measurable γ))
    (l.continuous.comp_continuousOn ((flux_smooth γ).continuousOn.mono hp))
  obtain ⟨ht,ht'⟩ := h (fun z => trialTransport γ U q c R z i) _ (htrans i) φ hφ.toC1
  obtain ⟨h₁,h₂,h₃⟩ := hD i
  refine (hb sys ha hz he i hf hg' h₁ h₂ h₃ φ (d φ) hφ.toC1 ht').trans ?_
  have h₀ := hd φ
  exact (add_le_add (mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ d φ*C)) ht).trans_eq
    (by ring)

end Glass
