import Next.ColumnsContinuous
import Next.GroupDerivative

/-! Fixed pattern, with no division by a varying mass. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ r δ C w : ℝ} {φ H₀ : ℝ → ℝ} {L N : ℕ}
    {κ ν : Type} [Fintype κ] [Fintype ν]

theorem continuous_group_deriv (hg : 1 < γ) (hc : IsCutProfile H₀) (w : ℝ)
    (m : Fin L → ℝ) (i : Fin L) :
    Continuous (fun z : (Fin L → ℝ) × ℝ => deriv (fun s =>
      shockField γ (-1) (blendMass (groupWeight H₀ w z.1 s) m i)) z.2) := by
  simp_rw [group_shock_deriv hg hc]
  refine Continuous.smul (continuous_finsetSum _ fun j _ =>
    (groupDerivative_continuous hc w i j).mul continuous_const) ?_
  have hb : Continuous (fun z : (Fin L → ℝ) × ℝ =>
      blendMass (groupWeight H₀ w z.1 z.2) m i) :=
    continuous_finsetSum _ fun j _ => (groupWeight_continuous hc w i j).mul continuous_const
  exact ((shockField_smooth hg (-1)).continuous_deriv (by simp)).comp hb

theorem SliceRange.cut_continuous (hr : SliceRange γ (reference γ) r δ C)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw' : 0 < w)
    (Y : ν → ℝ) (S : Finset κ) (v : SliceState L κ ν) (hv : v ∈ localDomain γ r δ L κ ν)
    (P : CutPattern L) (l : Fin L) :
    Continuous (fun z : (Fin L → ℝ) × ℝ => sliceCut γ H₀ φ w z.1 Y P z.2 v
      (snapshotMatrix γ H₀ φ w z.1 Y S z.2 v) l) := by
  obtain ⟨M,_,hM⟩ := hr.inverse_bound
  let A := fun z : (Fin L → ℝ) × ℝ => snapshotMatrix γ H₀ φ w z.1 Y S z.2 v
  have hA : Continuous (Function.uncurry A) := hr.snapshot_continuous hg hc hφ hw' Y S v hv
  have hZ (q : (Fin L → ℝ) × ℝ) := hM hc hφ hw' q.1 Y S q.2 v hv.1 hv.2
  have hu (q x) : IsUnit (A q x) := (hZ q x).1
  have hz (q x) : ‖A q x‖ ≤ M := (hZ q x).2.1
  have hi (q x) : ‖(A q x)⁻¹‖ ≤ M := (hZ q x).2.2
  let m := fun i => max (v.2.1 (la i)) 0
  simp only [sliceCut,cutAverage]
  refine (continuous_const (y := (∑ i : {i // P l i}, m i.val)⁻¹)).smul ?_
  refine continuous_finsetSum _ fun i _ => ?_
  simpa only [ordinaryColumn,mul_smul_comm,smul_mul_assoc] using
    (ordinaryColumn_continuous hA hu hz hi (sliceQ_spec hφ hw' Y v (la i.val)).2.2.1
      (continuous_group_deriv hg hc w m i.val))

theorem SliceRange.payment_continuous (hr : SliceRange γ (reference γ) r δ C)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < meshWidth 0 N)
    (S : Finset κ) (v : SliceState L κ (Fin (10*N))) (hv : v ∈ localDomain γ r δ L κ _)
    (P : CutPattern L) (x : ℝ) (l : Fin L) (d : Fin (10*N)) :
    Continuous (fun q : (Fin L → ℝ) × ℝ => snapshotPayment γ H₀ φ q.1 S P q.2 v x l d) := by
  by_cases hx : x ∈ meshCell 0 N d.val
  · simp only [snapshotPayment,slicePayment,indicator_of_mem hx]
    exact (continuous_const (y := sliceQ φ (meshWidth 0 N) (meshCenter N) v (la l) x)).smul
      (hr.cut_continuous hg hc hφ hw (meshCenter N) S v hv P l)
  simp only [snapshotPayment,slicePayment,indicator_of_notMem hx]
  exact continuous_const

end Glass.LeafTable
