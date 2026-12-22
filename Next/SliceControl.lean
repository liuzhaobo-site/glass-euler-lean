import Next.SliceExistence
import Next.ProfileStable
import Paper.Sections.MixIncrement

/-! §8.4. Uniform L¹ smallness and a single-valued choice on state space. -/
noncomputable section
open Set Metric Real MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ : ℝ}

theorem sliceR_small (hg : 1 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
      {H₀ φ : ℝ → ℝ} {w : ℝ}, IsCutProfile H₀ → IsLeafKernel φ → 0 < w →
      ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ) (v : SliceState L κ ν),
        positiveTotal v.2.1 ≤ δ →
        let R := sliceR γ H₀ φ w Z Y S t v
        Continuous R ∧ Integrable R ∧ (∫ x, ‖R x‖) ≤ 1/2 := by
  obtain ⟨K,hK,hb⟩ := label_bounds hg
  refine ⟨min 1 ((1/2)/K),by positivity,?_⟩
  intro L κ ν _ _ H₀ φ w hc hφ hw Z Y S t v hv
  obtain ⟨ha,hsmall⟩ := le_min_iff.mp hv
  have hq := sliceQ_spec hφ hw Y v
  have hr (i) := hb _ (sliceField_label (w := w) hc Z S t ha i)
  obtain ⟨hi,hb'⟩ := mix_integral (sliceQ φ w Y v) (sliceField γ H₀ w Z S t v)
    (fun i => (hq i).2.1) (fun i => (hq i).2.2.1) hK (fun i => (hr i).1)
    (V := positiveTotal v.2.1 / 2) (by rw [sliceQ_total hφ hw]; linarith)
  refine ⟨?_,hi,hb'.trans ?_⟩
  · unfold sliceR mixR
    exact continuous_finsetSum _ fun i _ => (hq i).1.smul continuous_const
  · replace hsmall := (le_div_iff₀ hK).mp hsmall
    linarith

/-- The same profile is selected regardless of the proof, mass allowance
or the reference used in the estimates. -/
def spatialProfile (γ : ℝ) (R : ℝ → GasMatrix) (A : GasMatrix) : Profile :=
  if h : ∃ u D, Reconstructed γ R A D u then h.choose else const (reference γ)

theorem Reconstructed_eq_spatialProfile {R : ℝ → GasMatrix} {A : GasMatrix} {D : ℝ}
    {u : Profile} (hg : 1 < γ) (hu : Reconstructed γ R A D u) :
    spatialProfile γ R A = u := by
  have h : ∃ u D, Reconstructed γ R A D u := ⟨u,D,hu⟩
  rw [spatialProfile,dite_eq_left h]
  obtain ⟨E,he⟩ := h.choose_spec
  exact hu.unique_state hg he.physical he.slice

variable {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

def sliceProfile (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (Y : ν → ℝ)
    (S : Finset κ) (t : ℝ) (v : SliceState L κ ν) :=
  spatialProfile γ (sliceR γ H₀ φ w Z Y S t v) (toTri v.2.2)

end Glass.LeafTable

