import Next.ActualMeasurable
import Next.CellReverse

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

def actualBooks (γ H c b : ℝ) (H₀ φ : ℝ → ℝ) (n : ℕ) (hN : 0 < N) : Books H c b N n :=
  fun σ => actualBook γ H₀ φ c b σ hN

def actualFields (γ H c b : ℝ) (H₀ φ : ℝ → ℝ) (n : ℕ) (hN : 0 < N) :=
  withCentres γ H₀ φ (cellSources γ H₀ φ (actualBooks γ H c b H₀ φ n hN))

def ActualTies (γ : ℝ) (H₀ φ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hN : 0 < N) (u : States H c b N n) : Prop :=
  let A := actualFields γ H c b H₀ φ n hN
  ∀ σ ρ x (i : x ∈ chamber σ) (j : x ∈ chamber ρ),
    IntertwinesAlong H₀ hw (A σ) (A ρ) ⟨x,i⟩ ⟨x,j⟩ (u σ ⟨x,i⟩)

theorem actual_readout {M B E R A : Order H N n → ℝ} {u : States H c b N n}
    (hr : RowRange γ r δ C K D) (hg : 1 < γ) (hH : 0 < H)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hres : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (hB : ∀ σ, B σ ≤ δ)
    (h : FieldSolution γ H₀ hw (actualFields γ H c b H₀ φ n hN) A E R u)
    (hi : InsideTotal γ M B (fun _ => r) u)
    (ht : ActualTies γ H₀ φ hw hN u) :
    CellReadout (G := actualBooks γ H c b H₀ φ n hN) hH hφ h := by
  intro hs
  refine ⟨?_,ht⟩
  intro σ p
  have hm (z t) (h' : t ∈ Icc 0 H) :
      u σ z t ∈ massRegion γ (M σ) (B σ) r H N n := interior_subset (hi σ z t h')
  exact (h.solve σ).actual_laws (hN := hN) hr hH hg hc hφ hres (hB σ) hm (hs σ) p
    ((h.solve σ).actual_measurable hr.toSpeedRange hH hg hc hφ hN (hB σ) hm p
      ((h.solve σ).acoustic (hs σ p)))

end Glass.LeafTable
