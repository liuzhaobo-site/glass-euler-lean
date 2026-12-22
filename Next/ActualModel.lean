import Next.ActualFamily

/-! §§7–9. A single explicit field on every chamber. Once the evolution
has been solved in the row neighbourhood, only agreement on ties needs
to be checked to read the entire family. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b r δ C K D : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {hN : 0 < N}

def ActualModel (γ H c b : ℝ) (H₀ φ : ℝ → ℝ) (n : ℕ) (hN : 0 < N)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) : Prop :=
  ∃ (r δ C K D : ℝ) (M B : Order H N n → ℝ),
    RowRange γ r δ C K D ∧
    (∀ σ, 2*H < M σ ∧ 11*b < B σ ∧ B σ ≤ δ ∧
      ∃ k, CellBounds γ H₀ φ hw (actualBook γ H₀ φ c b σ hN) k (M σ) (B σ) r) ∧
    ∀ u E, FieldSolution γ H₀ hw (actualFields γ H c b H₀ φ n hN)
      (fun σ => M σ + 1) E (fun _ => r + 1) u →
      InsideTotal γ M B (fun _ => r) u → ActualTies γ H₀ φ hw hN u

theorem ActualModel.cells (h : ActualModel γ H c b H₀ φ n hN hw)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hres : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n))) :
    CellModel γ H c b H₀ hφ n N hw := by
  obtain ⟨r,δ,C,K,D,m,b',hr,hbnd,ht⟩ := h
  refine ⟨r,δ,C,K,D,actualBooks γ H c b H₀ φ n hN,m,b',hr.toSpeedRange,hbnd,?_⟩
  intro hH u E hu hi
  exact actual_readout hr hg hH hc hφ hres (fun σ => (hbnd σ).2.2.1) hu hi (ht u E hu hi)

end Glass.LeafTable
