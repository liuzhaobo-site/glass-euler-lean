import Next.AcousticNear
import Paper.Sections.MapNear

open MeasureTheory Set Metric
open scoped ENNReal ContDiff
namespace Glass

/-- Used only after proving the sum is finite. -/
noncomputable def initialSize (p : State) (f : Profile) :=
  (eLpNorm (fun x => f x-p) ∞ (dx 1) + tv 1 f).toReal

theorem exact_initial_size {ρ : ℝ} {p : State} {f : Profile}
    (hρ : 0 ≤ ρ) (hf : Near 1 p ρ f) :
    0 ≤ initialSize p f ∧ initialSize p f ≤ ρ ∧
    ENNReal.ofReal (initialSize p f) = eLpNorm (fun x => f x-p) ∞ (dx 1) + tv 1 f ∧
    Near 1 p (initialSize p f) f := by
  have he := ENNReal.ofReal_toReal (hf.2.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨ENNReal.toReal_nonneg,?_,he,hf.1,he.ge⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf.2).trans_eq (ENNReal.toReal_ofReal hρ)

theorem soundPair_smooth (γ : ℝ) :
    ContDiffOn ℝ ∞ (soundPair γ) {u | Physical γ u} := by
  apply (contDiffOn_piLp _).mpr
  intro i
  fin_cases i
  · exact (pressure_smooth γ).log (fun _ h => h.2.ne')
  · exact (EuclideanSpace.proj 1 : State →L[ℝ] ℝ).contDiff.contDiffOn
  · exact contDiffOn_const (c := (0:ℝ))

theorem pair_size {γ : ℝ} {p : State} (hg : 1 < γ) (hp : Physical γ p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {ρ : ℝ} {f : Profile}, 0 ≤ ρ → ρ ≤ ε → Near 1 p ρ f →
    let u := soundPair γ ∘ f
    let up := soundPair γ p
    ENNReal.ofReal (initialSize up u) = eLpNorm (fun x => u x-up) ∞ (dx 1) + tv 1 u ∧
    Near 1 up (initialSize up u) u := by
  obtain ⟨r,hr,hD⟩ := nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  obtain ⟨C,hC⟩ := ((soundPair_smooth γ).mono hD).exists_lipschitzOnWith
    (by decide) (convex_closedBall p r) (isCompact_closedBall p r)
  refine ⟨r,hr,?_⟩
  intro ρ f hρ hle hf u up
  have H : Near 1 p r f :=
    ⟨hf.1,hf.2.trans (ENNReal.ofReal_le_ofReal hle)⟩
  exact (exact_initial_size (mul_nonneg C.coe_nonneg hr.le) (near_map hr H hC)).2.2

end Glass

