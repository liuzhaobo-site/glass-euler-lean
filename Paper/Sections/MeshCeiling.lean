import Paper.Sections.AcousticEdges
import Paper.Sections.EarlyWindow

/-! §8.5. No terminal acoustic mass survives in the mesh. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}
variable {φ : ℝ → ℝ} {w u z s x C K D : ℝ} {c : ν → ℝ} {J : Finset ι} {O : Finset κ}

namespace MeshPlan

theorem ceiling (hm : MeshPlan a d k P c J O φ w)
    (ht : BookTrial a d k P h B) (hs : TotalStrength a d k P C K V)
    (hf : ∀ l ∈ J, ∀ t ∈ Icc 0 H, a.m l t ≤ ∫ s in Icc t H, debit P H l s) :
    ∀ p ∈ MeshAcoustic a d, p.2+p.1/2 ≤ H/4+107 := by
  apply trace_potential_upper hm.small.1 (fun _ h => ⟨h.1.2,h.2.1.2⟩)
  rintro ⟨u,z⟩ ⟨hu,hz,(⟨l,hl⟩|⟨i,hi⟩)⟩
  · by_cases hj : l ∈ J
    · exact Or.inr ((hm.compensate ht l hu hl (hf l hj u hu)).gain
        hm.small.1 hm.small.2 hm.kernel)
    left
    change z+u/2 ≤ _
    linarith [(abs_le.mp (hm.target_window l hj hu hz hl).2).2]
  · by_cases ho : i ∈ O
    · exact Or.inr ((hm.launched ht hs i ho hu hi).gain hm.small.1 hm.small.2 hm.kernel)
    left
    change z+u/2 ≤ _
    linarith [(abs_le.mp (hm.principal_window i ho hu hz hi).2).2]

theorem cleared (hm : MeshPlan a d k P c J O φ w) (hH : 512 ≤ H)
    (ht : BookTrial a d k P h B) (hs : TotalStrength a d k P C K V)
    (hf : ∀ l ∈ J, ∀ t ∈ Icc 0 H, a.m l t ≤ ∫ s in Icc t H, debit P H l s) :
    ∀ x ∈ Icc (-1:ℝ) 2, (∀ l, a.labelDensity H x l = 0) ∧ ∀ i, d.labelDensity H x i = 0 := by
  intro x hx
  have hu : H ∈ Icc 0 H := ⟨by linarith,le_rfl⟩
  have hn : (H,x) ∉ MeshAcoustic a d := by
    intro he
    have hb : x+H/2 ≤ H/4+107 := hm.ceiling ht hs hf _ he
    linarith [hx.1]
  constructor
  · exact fun l => le_antisymm (le_of_not_gt fun hl =>
      hn ⟨hu,hx,Or.inl ⟨l,hl⟩⟩) (a.density_pos hu x l)
  exact fun i => le_antisymm (le_of_not_gt fun hi =>
    hn ⟨hu,hx,Or.inr ⟨i,hi⟩⟩) (d.density_pos hu x i)

end MeshPlan
end Glass
