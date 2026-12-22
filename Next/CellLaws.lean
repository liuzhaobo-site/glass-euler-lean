import Next.CellFlux
import Next.RowFamily

/-! §7.2. Only the measurable routing and projection laws remain to be read. -/
noncomputable section
open Set Metric Real MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H γ c b r δ C K D : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

variable {B : CellField c b σ}

structure CellLaws (γ : ℝ) (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (σ : Order H N n) (F : FieldRun H N n) (v : ℝ → EState H N n) : Prop where
  data : MeasurableRows F.P
  route : ∀ j : LaunchBatch H N, ∀ᵐ t ∂volume.restrict (Ico (launchTime j) (launchEnd j)),
    ∀ᵐ x : ℝ, (¬ Silent (F.P t x) → x ∈ meshCell 0 N (F.P t x).dest.val) ∧
      (∀ a, (F.P t x).payer a = σ.symm (comp H N n (a,j))) ∧
      (F.P t x).w = atLaunch H₀ hw j (v (launchTime j)) (F.P t x).dest
  rows : MeshRows γ F H₀ (Equiv.refl _) (sortedTag σ)
    (DyadicLabel.indices (TrialLabels.embed H N n)) (principalSet H N n)

theorem Solves.cell_rows (h : Solves γ H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ B)) u)
    (hH : 0 < H) (hφ : IsLeafKernel φ)
    (hs : ∀ p, StrictVelocities H N n (actualRate hw.1
      (sampled H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ B))) p (u p)))
    (p : Branch c b σ) :
    let F := h.read hφ hs (orbitBook hH H₀ hw B u)
      (fun z => extendedPath hH.le (gasPath γ H₀ φ (u z))) p
    CellLaws γ H₀ hw σ F (u p) → RowLaws γ H₀ hw σ F (u p)
      (actualRate hw.1 (sampled H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ B))) p (u p)) := by
  intro F hl
  exact ⟨h.cell_flux hH hφ hs p,hl.data,cell_reads_rate hH hw γ H₀ φ B u p,hl.route,hl.rows⟩

end Glass.LeafTable
