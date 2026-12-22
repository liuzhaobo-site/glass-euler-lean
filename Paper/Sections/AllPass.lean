import Paper.Sections.FirstPass
import Paper.Sections.PassedAmount

/-! §9.2. Designations for the entire finite hierarchy. The fallback
weight has no designated leaf. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}


variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {N n : ℕ}
    {c b : ℝ} {J : Finset ι} {tag : CellTag ι N n}
    {W : Weights N c b} {F : MeshRun ι κ ν N n H}
    {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}

structure AllPass (γ : ℝ) (J : Finset ι) (tag : CellTag ι N n) (W : Weights N c b)
    (F : MeshRun ι κ ν N n H) (r : Fin (10*N) → ν) (i : Fin (n+1) → Fin (10*N) → κ)
    (y : ν → ℝ) (O : Finset κ) (φ : ℝ → ℝ) : Prop where
  base : F.W 0 = W.val
  range : ∀ u, y u ∈ Icc (-(1:ℝ)/8) (9/8)
  mesh : MeshAssignments F.a F.d F.k F.P y J O φ (meshWidth 0 N) F.τ F.y
  center : ∀ u, y (r u) = meshCenter N u
  site : ∀ j u, F.y (tag j u) = meshCenter N u
  mass : ∀ j u, F.d.m (i j u) 0 = b / 4^j.val
  hit : ∀ j u, F.d.X (i j u) (F.τ (tag j u)) = meshCenter N u
  active : ∀ j u, ActiveCell F.a F.d F.k F.P γ F.U F.v F.R φ (meshWidth 0 N)
    (meshCenter N u) (tag j u) (i j u) (r u)

variable {y : ν → ℝ} {O : Finset κ} {φ : ℝ → ℝ}

theorem AllPass.first (ha : AllPass γ J tag W F r i y O φ) : FirstPass γ J tag W F :=
  ⟨ha.base,y,O,φ,ha.range,ha.mesh,fun u => ⟨r u,i 0 u,ha.center u,ha.site 0 u,
    by simpa using ha.mass 0 u,ha.hit 0 u,ha.active 0 u⟩⟩

/-- Weights are indexed as in the paper. The index n+1 is the first
unassigned generation, and still has a cost. -/
structure ShareBound (G c b : ℝ) (F : MeshRun ι κ ν N n H)
    (w : ℕ → Fin (10*N) → ℝ) : Prop where
  realized : ∀ j : Fin (n+1), w j.val = F.W j
  nonneg : ∀ j ≤ n+1, ∀ u, 0 ≤ w j u
  total : ∀ j ≤ n, (∑ u, w (j+1) u) ≤ G*(generationMass c b j)^2

theorem ShareBound.initial {G : ℝ} {w : ℕ → Fin (10*N) → ℝ}
    (hs : ShareBound G c b F w) (ha : AllPass γ J tag W F r i y O φ) :
    (∑ u, w 0 u) ≤ c*b^6 := by
  have hz : w 0 = W.val := (hs.realized 0).trans ha.base
  rw [hz]
  exact W.property.2

end Glass
