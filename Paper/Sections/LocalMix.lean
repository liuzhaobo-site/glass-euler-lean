import Paper.Sections.FiniteSwitch
import Paper.Sections.MixIncrement
import Paper.Sections.TimeReconstruction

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

def LocalMix (H : ℝ) (q : ℝ → ι → ℝ → ℝ) (R : ℝ → ι → GasMatrix) : Prop :=
  ∃ (E : Finset ℝ) (A B K M : ℝ), 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ K ∧ 0 ≤ M ∧
  ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, s < t → (∀ u ∈ E, u ∉ Ioo s t) →
    (∀ i, (∫ x, q t i x) ≤ M) ∧
    (∀ i, (∫ x, |q s i x - q t i x|) ≤ A * dist s t) ∧
    ∃ U W : ι → GasMatrix,
      (∀ x, mixR (fun i => q s i x) (R s) = mixR (fun i => q s i x) U) ∧
      (∀ x, mixR (fun i => q t i x) (R t) = mixR (fun i => q t i x) W) ∧
      (∀ i, ‖U i‖ ≤ K) ∧ (∀ i, ‖U i - W i‖ ≤ B * dist s t)

theorem LocalMix.variation (hm : LocalMix H q R)
    (hi : ∀ s ∈ Icc 0 H, ∀ i, Integrable (q s i))
    (hn : ∀ s ∈ Icc 0 H, ∀ i x, 0 ≤ q s i x) :
    MixVariation H q R := by
  obtain ⟨E,A,B,K,M,hA,hB,hK,hM,h⟩ := hm
  refine ⟨Fintype.card ι * (A*K + M*B),by positivity,?_⟩
  apply finite_switch_l1 (μ := volume) (fun s x => mixR (fun i => q s i x) (R s)) E
  · exact fun s hs => integrable_finsetSum _ (fun i _ => (hi s hs i).smul_const (R s i))
  intro s hs t ht hst he
  obtain ⟨hm',hδ,U,W,hu,hw,hk,hb⟩ := h s hs t ht hst he
  simp only [hu,hw]
  exact mix_increment (hi s hs) (hi t ht) (hn t ht) hm' hδ hk hb

end Glass
