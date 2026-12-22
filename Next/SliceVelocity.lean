import Next.CentreField
import Next.CentreRegular

/-! §7.2. Instantaneous flow and flux, evaluated at an arbitrary state.
The switching pattern and launch step are fixed during this evaluation. -/
noncomputable section
open Set Metric Real MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ w r δ C K D : ℝ} {φ H₀ : ℝ → ℝ}
    {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

def sliceVelocity (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (Y : ν → ℝ)
    (S : Finset κ) (τ : κ → ℝ) (a : ℝ) (P : CutPattern L) (t : ℝ) (v : SliceState L κ ν) :
    Labels (Fin L) κ ν → ℝ :=
  Sum.elim (Sum.elim (leftVelocity γ H₀ φ w Z Y S P t v)
    (rightVelocity γ H₀ φ w Z Y S τ a t v)) (fun _ => 0)

def slicePhi (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (Y : ν → ℝ)
    (S : Finset κ) (τ : κ → ℝ) (a : ℝ) (P : CutPattern L) (t : ℝ) (v : SliceState L κ ν)
    (x : ℝ) :=
  mixPhi (fun i => sliceQ φ w Y v i x) (sliceVelocity γ H₀ φ w Z Y S τ a P t v)
    (sliceField γ H₀ w Z S t v)

def sliceFlux (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (Y : ν → ℝ)
    (S : Finset κ) (τ : κ → ℝ) (a : ℝ) (P : CutPattern L) (t : ℝ) (v : SliceState L κ ν) :=
  -(∫ x in (0:ℝ)..1, stateMatrix γ (sliceProfile γ H₀ φ w Z Y S t v x) *
    slicePhi γ H₀ φ w Z Y S τ a P t v x)

theorem SpeedRange.velocity_bound (h : SpeedRange γ r δ C K D)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ) (a : ℝ)
    (P : CutPattern L) (t : ℝ) (v : SliceState L κ ν) (hv : positiveTotal v.2.1 ≤ δ)
    (hm : v.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r) (i : Labels (Fin L) κ ν) :
    |sliceVelocity γ H₀ φ w Z Y S τ a P t v i| ≤ 3/2 := by
  rcases i with (l|i)|k
  · change |leftVelocity γ H₀ φ w Z Y S P t v l| ≤ _
    have h₁ := abs_lt.mp (h.left hg hc hφ hw Z Y S P t v hv hm l)
    rw [abs_le]
    constructor <;> linarith
  · change |rightVelocity γ H₀ φ w Z Y S τ a t v i| ≤ _
    have h₁ := abs_lt.mp (h.right hg hc hφ hw Z Y S τ a t v hv hm i)
    rw [abs_le]
    constructor <;> linarith
  · change |(0:ℝ)| ≤ 3/2
    norm_num

end Glass.LeafTable

