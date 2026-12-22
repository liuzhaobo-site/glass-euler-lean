import Paper.Sections.TrialWeakDefect
import Paper.Sections.FluxDerivativeBound

/-! §9.3. Reduction to the signed transport integral, retaining cancellations
within each principal group. A bound for each normalized C¹ test is enough. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V J : ℝ} {p : State} {U : Path} {ι : Type} [Fintype ι]
    {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ} {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}

def trialTransport (γ : ℝ) (U : Path) (q : ℝ → ι → ℝ → ℝ) (c : ℝ → ι → ℝ)
    (R : ℝ → ι → GasMatrix) (z : ℝ × ℝ) :=
  transportFlux γ (trialZ γ U z.1 z.2) (fun i => q z.1 i z.2) (c z.1) (R z.1)

theorem trial_weak_bound (hg : 1 < γ) (hH : 0 ≤ H) (p : State) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ {V J : ℝ} {ι : Type} [Fintype ι] {U : Path} {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ}
      {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix},
    TrialSystem γ H V J p U A q c R →
    (∀ᵐ x ∂dx 1, AbsolutelyContinuousOnInterval (fun t => trialZ γ U t x) 0 H) →
    (∀ᵐ z ∂volume.restrict (strip 1 H), ‖trialZ γ U z.1 z.2-stateMatrix γ p‖ ≤ r) →
    IntegrableOn (fun z => ‖compatError (trialZ γ U) (trialPhi q c R) z.1 z.2‖) (strip 1 H) →
    ∀ i : Fin 3, IntegrableOn (fun z => U z.1 z.2 i) (strip 1 H) →
    IntegrableOn (fun z => flux γ (U z.1 z.2) i) (strip 1 H) →
    IntegrableOn (fun z => trialDefect γ U q c R z i) (strip 1 H) →
    IntegrableOn (fun z => deriv (fun y => flux γ (U z.1 y) i) z.2) (strip 1 H) →
    IntegrableOn (fun z => trialTransport γ U q c R z i) (strip 1 H) →
    ∀ (φ : Test) (B : ℝ), IsTestC1 1 H φ → (∀ z, |φ z| ≤ B) →
    |weak 1 H U (fun u => u i) (fun u => -(flux γ u i)) φ| ≤
      B * C * (∫ z in strip 1 H, ‖compatError (trialZ γ U) (trialPhi q c R) z.1 z.2‖) +
      |∫ z in strip 1 H, trialTransport γ U q c R z i * φ z| := by
  obtain ⟨r,C,hr,hC,h⟩ := flux_derivative_bound γ p
  refine ⟨r,C,hr,hC,?_⟩
  intro V J ι inst U A q c R sys ha hz he i hf hg' hd hs ht φ B hp hb
  let Z := trialZ γ U
  let E := compatError Z (trialPhi q c R)
  let f := fun z => trialDefect γ U q c R z i * φ z
  let g := fun z => trialTransport γ U q c R z i * φ z
  have hi : IntegrableOn f (strip 1 H) := strip_mul_continuous hd hp.1.continuous
  have hj : IntegrableOn g (strip 1 H) := strip_mul_continuous ht hp.1.continuous
  have hB := (abs_nonneg _).trans (hb (0,0))
  have hfg : |∫ z in strip 1 H, f z + g z| ≤
      B * C * (∫ z in strip 1 H, ‖E z.1 z.2‖) := by
    rw [← Real.norm_eq_abs,← integral_const_mul]
    apply norm_integral_le_of_norm_le (he.const_mul _)
    filter_upwards [hz] with z hz'
    let W := fderiv ℝ (stateMatrixInverse γ) (Z z.1 z.2) (E z.1 z.2 * Z z.1 z.2)
    change ‖(W i - trialTransport γ U q c R z i) * φ z +
      trialTransport γ U q c R z i * φ z‖ ≤ B*C*‖E z.1 z.2‖
    rw [sub_mul,sub_add_cancel,norm_mul,Real.norm_eq_abs (φ z),mul_comm,mul_assoc B]
    exact mul_le_mul (hb z) ((PiLp.norm_apply_le W i).trans (h _ hz' _)) (norm_nonneg _) hB
  rw [trial_weak_defect hg hH sys ha i hp hf hg' hd hs,abs_neg]
  rw [integral_add hi hj] at hfg
  have H₀ (a b : ℝ) : |a| ≤ |a+b| + |b| := by
    simpa only [add_sub_cancel_right] using abs_sub (a+b) b
  exact (H₀ (∫ z in strip 1 H, f z) (∫ z in strip 1 H, g z)).trans (add_le_add hfg le_rfl)

end Glass
