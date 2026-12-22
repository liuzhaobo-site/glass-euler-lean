import Next.CellBounds
import Next.RowReverse

/-! §8.4. Reduce the field to a measurable allocation on each slice. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b r δ C K D : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

def CellModel (γ H c b : ℝ) (H₀ : ℝ → ℝ) (hφ : IsLeafKernel φ) (n N : ℕ)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) : Prop :=
  ∃ (r δ C K D : ℝ) (G : Books H c b N n) (M B : Order H N n → ℝ),
    SpeedRange γ r δ C K D ∧
    (∀ σ, 2*H < M σ ∧ 11*b < B σ ∧ B σ ≤ δ ∧
      ∃ k, CellBounds γ H₀ φ hw (G σ) k (M σ) (B σ) r) ∧
    ∀ (hH : 0 < H) u E (h : FieldSolution γ H₀ hw (withCentres γ H₀ φ (cellSources γ H₀ φ G))
      (fun σ => M σ + 1) E (fun _ => r + 1) u),
      InsideTotal γ M B (fun _ => r) u → CellReadout hH hφ h

theorem CellModel.rows {hφ : IsLeafKernel φ} (h : CellModel γ H c b H₀ hφ n N hw)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hH : 0 < H) :
    RowModel γ H c b H₀ hφ n N hw := by
  obtain ⟨r,δ,C,K,D,G,m,b',hr,hbnd,hrd⟩ := h
  refine ⟨r,δ,C,K,D,cellSources γ H₀ φ G,m,b',hr,?_,?_⟩
  · intro σ
    obtain ⟨h₁,h₂,h₃,k,hk⟩ := hbnd σ
    exact ⟨h₁,h₂,h₃,hk.source hr hg hc hφ h₃⟩
  · intro _ u E hu hi
    exact (hrd hH u E hu hi).rows

end Glass.LeafTable
