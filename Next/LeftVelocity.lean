import Next.RightRegular
import Next.CorrectionDensity
import Next.CorrectionUnion
import Next.LeftEdges

/-! §8.1. Extend the preceding region by truncation at the incoming
edge. This handles overlapping envelopes away from the true orbit. -/
noncomputable section
open Set Metric Real MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ w r δ C K D : ℝ} {φ H₀ : ℝ → ℝ}
    {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

def prior (w : ℝ) (P : CutPattern L) (X : Fin L → ℝ) (l : Fin L) :=
  intervalUnion (leftEdge w P X) (fun i => min (rightEdge w P X i) (leftEdge w P X l))

def priorCost (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (Y : ν → ℝ)
    (S : Finset κ) (P : CutPattern L) (t : ℝ) (v : SliceState L κ ν) (l : Fin L) :=
  speedCorrection γ (sliceQ φ w Y v) (sliceField γ H₀ w Z S t v) (prior w P v.1.1 l)

def leftVelocity (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (Y : ν → ℝ)
    (S : Finset κ) (P : CutPattern L) (t : ℝ) (v : SliceState L κ ν) (l : Fin L) :=
  sliceSpeed γ H₀ φ w Z Y S t v 1 (leftEdge w P v.1.1 l)
    (blockMass P (fun i => v.2.1 (la i)) l) (priorCost γ H₀ φ w Z Y S P t v l)

theorem blockMass_le_total (P : CutPattern L) (v : SliceState L κ ν) (l : Fin L) :
    |blockMass P (fun i => v.2.1 (la i)) l| ≤ positiveTotal v.2.1 := by
  obtain ⟨ha,hb⟩ := blockMass_bounds P (fun i => v.2.1 (la i)) l
  rw [abs_of_nonneg ha]
  apply hb.trans
  simp only [positiveTotal,Fintype.sum_sum_type]
  apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_right _ _)

theorem SpeedRange.left (h : SpeedRange γ r δ C K D) (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (P : CutPattern L) (t : ℝ)
    (v : SliceState L κ ν) (hv : positiveTotal v.2.1 ≤ δ)
    (hm : v.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r) (l : Fin L) :
    |leftVelocity γ H₀ φ w Z Y S P t v l - 1| < 1/2 :=
  h.speed hg hc hφ hw Z Y S t v hv hm (Or.inr rfl) _ _ _
    ((blockMass_le_total P v l).trans hv)
    ((slice_correction_bound hg hc hφ hw Z Y S t v _).trans hv)

end Glass.LeafTable

