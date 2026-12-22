import Next.MeanProjection
import Next.MeanTangent
import Next.BranchMean

/-! §7.3. In a small neighbourhood reconstruct with a projected matrix.
Along a trajectory of the prescribed mean equation the projection drops out. -/
noncomputable section
open Set Metric Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H w : ℝ} {p : State} {H₀ : ℝ → ℝ}
    {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν] {S : Finset κ}
    {a : TrialBand (Fin L) .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {A : ℝ → GasMatrix} {U : Path}

theorem SpatialMean.tri (h : SpatialMean γ p a d k H₀ w S A U) :
    ∀ t ∈ Icc 0 H, toTri (A t) = A t :=
  toTri_ac h.2.1 (by rw [h.1,toTri_stateMatrix]) h.tangent

theorem SpatialMean.unproject {D : ℝ} (h : SpatialMean γ p a d k H₀ w S A U)
    (hr : ∀ t ∈ Icc 0 H, Reconstructed γ (spatialR γ a d k H₀ w S t) (toTri (A t)) D (U t)) :
    ∀ t ∈ Icc 0 H, Reconstructed γ (spatialR γ a d k H₀ w S t) (A t) D (U t) := by
  intro t ht
  exact (h.tri t ht) ▸ hr t ht

end Glass
