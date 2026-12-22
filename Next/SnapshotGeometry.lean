import Next.SnapshotTests
import Next.MatrixBounds

/-! §§7.3, 8.4. Geometry for the instantaneously reconstructed profile.
The generator parameters are controlled by the actual mass of the current
state, while the existence threshold is uniform over the whole region. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

theorem RowRange.snapshot_geometry {r δ C K D γ : ℝ} (hr : RowRange γ r δ C K D)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (σ : Order H N n) (j : LaunchBatch H N) (u : EState H N n)
    (d : Fin (10*N)) (Z : Fin (count H N n) → ℝ) (t : ℝ) (v : EState H N n)
    (hv : positiveTotal v.2.1 ≤ δ)
    (hm : v.2.2 ∈ Metric.closedBall (stateMatrix γ (reference γ)) r) (x : ℝ) :
    let w := meshWidth 0 N
    let Y₀ := meshCenter N
    let S := principalSet H N n
    let A := snapshotMatrix γ H₀ φ w Z Y₀ S t v
    ∃ V ε, BookExistence γ (stateMatrix γ (reference γ) 0 0) ε ∧
      (routedBook σ j (atLaunch H₀ hw j u) d CellPairs.zero).Geometry γ
        (stateMatrix γ (reference γ) 0 0) (positiveTotal v.2.1) (A x 0 0) V A
        (fun i => sliceQ φ w Y₀ v i x) (sliceMass H₀ w Z S t v)
        (sliceField γ H₀ w Z S t v) (sliceColumns γ H₀ φ w Z Y₀ S t v A) ∧
      δ ≤ ε := by
  intro w Y₀ S A
  obtain ⟨V,ε,hV,hε,he,hz⟩ := hr.tests
  have ha := (hr.estimates hc hφ hw.1 Z Y₀ S t v δ hv le_rfl hm).2.2.2
  obtain ⟨hctrl,hscale⟩ := hz (sliceProfile γ H₀ φ w Z Y₀ S t v)
    (continuous_iff_continuousAt.mpr fun z => (ha.slice.1 z).continuousAt)
    (hr.matrix_near hc hφ hw.1 Z Y₀ S t v hv le_rfl hm)
  have hcol := snapshot_columns (hw := hw) hg hc hφ hf σ j u d Z t v A (hv.trans hV)
  have hb (i : FieldLabel H N n) : |sliceMass H₀ w Z S t v i| ≤ positiveTotal v.2.1 := by
    have h := sliceMass_bounds (w := w) hc Z S t v i
    exact (abs_of_nonneg h.1).trans_le h.2
  refine ⟨V,ε,he,?_,hV.trans hε⟩
  refine ⟨hcol.weight,hcol.flag,hscale x,fun i => (sliceQ_spec hφ hw.1 Y₀ v i).2.1 x,
    fun l => ⟨hb (la l),rfl⟩,fun i => ⟨hb (ld i),rfl⟩,fun _ => rfl,
    hctrl,?_,⟨0,0,hcol.out⟩,?_,hcol.stationary⟩
  · intro l
    obtain ⟨_,hl⟩ := hcol.left l
    exact ⟨_,_,hl⟩
  · intro i
    obtain ⟨_,hi⟩ := hcol.input hg i
    exact ⟨_,_,hi⟩

end Glass.LeafTable
