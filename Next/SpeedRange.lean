import Next.GasLip
import Next.AcousticLocal
import Paper.Sections.PrincipalDrift
import Paper.Sections.SpeedBandClose

/-! §8.1. At arbitrary points of state space the evaluation of (8.1)
stays in the strict bands, independent of the number of labels. -/
noncomputable section
open Set Metric Real MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ w r δ C K D : ℝ} {φ H₀ : ℝ → ℝ}

structure SpeedRange (γ r δ C K D : ℝ) : Prop extends GasRange γ (reference γ) r δ C K where
  lip_pos : 0 < D
  strict : ∀ (σ : ℝ), (σ = -1 ∨ σ = 1) → ∀ (u : Glass.State) (m e : ℝ),
    Physical γ u → ‖u - reference γ‖ ≤ K * (C * δ + r) → |m| ≤ δ → |e| ≤ δ →
    |acousticVelocity γ σ u m e - σ| < 1/2
  lip : ∀ (σ : ℝ), (σ = -1 ∨ σ = 1) → ∀ (u v : Glass.State) (m m' e e' : ℝ),
    ‖u - reference γ‖ ≤ K * (C * δ + r) → ‖v - reference γ‖ ≤ K * (C * δ + r) →
    |m| ≤ δ → |m'| ≤ δ → |e| ≤ δ → |e'| ≤ δ →
    |acousticVelocity γ σ u m e - acousticVelocity γ σ v m' e'| ≤
      D * (‖u-v‖ + |m-m'| + |e-e'|)

theorem speed_range (hg : 1 < γ) : ∃ r δ C K D, SpeedRange γ r δ C K D := by
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨a,ha,hs⟩ := speed_band_close hg hp (acousticC_reference hg)
  obtain ⟨b,D,hb,hD,hl⟩ := acousticVelocity_local hg hp
  obtain ⟨r,δ,C,K,h,h₁,h₂⟩ := gas_range hg hp (min a b) (lt_min ha hb)
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₂
  refine ⟨r,δ,C,K,D,h,hD,?_,?_⟩
  · intro σ hσ u m e hu hn hm he
    rw [acousticVelocity_eq]
    exact hs u hu (hn.trans h₃) m e σ (hm.trans h₅) (he.trans h₅) hσ
  · intro σ hσ u v m m' e e' hu hv hm hm' he he'
    exact hl σ hσ u v m m' e e' (hu.trans h₄) (hv.trans h₄) (hm.trans h₆)
      (hm'.trans h₆) (he.trans h₆) (he'.trans h₆)

variable {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

def sliceSpeed (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (Y : ν → ℝ)
    (S : Finset κ) (t : ℝ) (v : SliceState L κ ν) (σ x m e : ℝ) :=
  acousticVelocity γ σ (sliceProfile γ H₀ φ w Z Y S t v x) m e

theorem SpeedRange.speed (h : SpeedRange γ r δ C K D) (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ) (v : SliceState L κ ν)
    (hv : positiveTotal v.2.1 ≤ δ) (hm : v.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r)
    {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) (x m e : ℝ) (ha : |m| ≤ δ) (he : |e| ≤ δ) :
    |sliceSpeed γ H₀ φ w Z Y S t v σ x m e - σ| < 1/2 := by
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨hu,hn⟩ := h.physical_near hp hc hφ hw Z Y S t v hv hm x
  exact h.strict σ hσ _ m e hu hn ha he

end Glass.LeafTable

