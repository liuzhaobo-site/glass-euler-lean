import Paper.Sections.ReverseTarget
import Paper.Sections.Charts
import Paper.Sections.Travel

/-! A single globally Lipschitz entropy observable works for every
profile sufficiently close to the reference state, before taking fixed points. -/

open MeasureTheory Metric
open scoped NNReal
namespace Glass

theorem entropy_extension {γ : ℝ} (hg : 1 < γ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ (E : State → ℝ) (K : ℝ≥0), LipschitzWith K E ∧
      ∀ f : Profile, Near 1 (reference γ) ρ f →
        ∀ᵐ x ∂dx 1, E (f x) = entropy γ (f x) := by
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  have hd : ContDiffAt ℝ 1 (entropy γ) (reference γ) :=
    ((entropy_smooth hg).contDiffAt ((physical_open hg).mem_nhds hp)).of_le (by decide)
  obtain ⟨K,U,hU,hK⟩ := hd.exists_lipschitzOnWith
  obtain ⟨ρ,hρ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hU
  obtain ⟨E,hE,he⟩ := hK.extend_real
  refine ⟨ρ,hρ,E,K,hE,?_⟩
  intro f hf
  filter_upwards [near_ae hρ.le hf] with x hx
  exact (he (hsub (show f x ∈ closedBall (reference γ) ρ by
    rwa [mem_closedBall,dist_eq_norm]))).symm

end Glass
