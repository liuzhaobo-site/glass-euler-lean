import Paper.Sections.SpatialColumn
import Paper.Sections.MeshSchedule
import Paper.Sections.CutTransport

/-! §9.3. Exact signs and indices for the allocation and cut cancellation. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]


def moved (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (S : Finset κ) (t x : ℝ) :=
  ∑ e, (spaceRate F.P e t • spatialColumn γ F H₀ S t e x -
    (F.P t x).rate e • meshColumns γ F H₀ S t e)

def runSource (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (S : Finset κ) (t x : ℝ) :=
  let Z := stateMatrix γ (F.U t x)
  (∑ e, spaceRate F.P e t • spatialColumn γ F H₀ S t e x) +
    (∑ l, F.a.labelDensity t x l • (Z * cutSlope γ F.a H₀ (meshWidth 0 N) t l * Z⁻¹)) -
      runMixSum γ F t x

theorem source_split (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (S : Finset κ) (t x : ℝ) :
    runSource γ F H₀ S t x = moved γ F H₀ S t x +
      (∑ l, cutLeafSource γ F.a F.U H₀ N t l x) + rateError γ F H₀ S t x := by
  simp only [runSource,moved,cutLeafSource,rateError,sumColumn,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun l u => cellCorrection γ F.a F.U H₀ N u l t x)]
  abel

end Glass
