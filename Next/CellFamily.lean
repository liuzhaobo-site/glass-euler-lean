import Next.CellLaws

/-! §8.4. Use an instantaneous book for all balance and mean equations. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b r δ C K D : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

abbrev Books (H c b : ℝ) (N n : ℕ) := ∀ σ : Order H N n, CellField c b σ

def cellSources (γ : ℝ) (H₀ φ : ℝ → ℝ) (G : Books H c b N n) : Sources H c b N n :=
  fun σ => cellSource γ H₀ φ (G σ)

variable {G : Books H c b N n} {M B R : Order H N n → ℝ} {u : States H c b N n}

def CellReadout (hH : 0 < H) (hφ : IsLeafKernel φ)
    (h : FieldSolution γ H₀ hw (withCentres γ H₀ φ (cellSources γ H₀ φ G)) M B R u) : Prop :=
  let A := withCentres γ H₀ φ (cellSources γ H₀ φ G)
  ∀ hs : ∀ σ p, StrictVelocities H N n (actualRate hw.1 (sampled H₀ hw (A σ)) p (u σ p)),
  let P := fun σ => orbitBook hH H₀ hw (G σ) (u σ)
  (∀ σ p, CellLaws γ H₀ hw σ
      ((h.solve σ).read hφ (hs σ) (P σ)
        (fun z => extendedPath hH.le (gasPath γ H₀ φ (u σ z))) p)
      (u σ p)) ∧
    ∀ σ ρ x (i : x ∈ chamber σ) (j : x ∈ chamber ρ),
      IntertwinesAlong H₀ hw (A σ) (A ρ) ⟨x,i⟩ ⟨x,j⟩ (u σ ⟨x,i⟩)


theorem CellReadout.rows {hH : 0 < H} {hφ : IsLeafKernel φ}
    {h : FieldSolution γ H₀ hw (withCentres γ H₀ φ (cellSources γ H₀ φ G)) M B R u}
    (hl : CellReadout hH hφ h) : RowReadout hH.le hφ h := by
  intro hs
  obtain ⟨hp,he⟩ := hl hs
  exact ⟨fun σ => orbitBook hH H₀ hw (G σ) (u σ),
    fun σ p => (h.solve σ).cell_rows (B := G σ) hH hφ (hs σ) p (hp σ p),he⟩

end Glass.LeafTable
