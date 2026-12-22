import Paper.Sections.LocalMix
import Paper.Sections.BandIncrements

/-! §8.4. One-sided generators at a switch may differ. Only their
density-weighted sum must match the actual coefficient at that time. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

variable {ι : Type} [Fintype ι] {q : ℝ → ι → ℝ → ℝ} {R : ℝ → ι → GasMatrix}

def GeneratorPieces (H : ℝ) (q : ℝ → ι → ℝ → ℝ) (R : ℝ → ι → GasMatrix) : Prop :=
  ∃ (E : Finset ℝ) (B K : ℝ), 0 ≤ B ∧ 0 ≤ K ∧
  ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, s < t → (∀ u ∈ E, u ∉ Ioo s t) →
    ∃ U W : ι → GasMatrix,
      (∀ x, mixR (fun i => q s i x) (R s) = mixR (fun i => q s i x) U) ∧
      (∀ x, mixR (fun i => q t i x) (R t) = mixR (fun i => q t i x) W) ∧
      (∀ i, ‖U i‖ ≤ K) ∧ (∀ i, ‖U i - W i‖ ≤ B * dist s t)

theorem GeneratorPieces.localMix {κ ν : Type} [Fintype κ] [Fintype ν]
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {T : ℝ → Labels ι κ ν → GasMatrix}
    (hp : GeneratorPieces H (bandsQ a d k) T)
    (ha : a.SmoothLabels) (hd : d.SmoothLabels) (hk : k.SmoothLabels) :
    LocalMix H (bandsQ a d k) T := by
  obtain ⟨E,B,K,hB,hK,h⟩ := hp
  obtain ⟨A,M,hA,hM,hi⟩ := bandsQ_increments ha hd hk
  exact ⟨E,A,B,K,M,hA,hB,hK,hM,fun s hs t ht hst he =>
    ⟨(hi s hs t ht).1,(hi s hs t ht).2,h s hs t ht hst he⟩⟩

end Glass
