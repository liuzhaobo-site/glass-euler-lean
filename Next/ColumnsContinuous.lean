import Next.MatrixBounds
import Next.InverseRegular
import Next.PrincipalContinuous

/-! §8.4. All three mass columns at a fixed state. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H c b : ℝ} {N n : ℕ} {σ : Order H N n}
    {H₀ : ℝ → ℝ} {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

variable {γ r δ C w : ℝ} {φ : ℝ → ℝ} {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

theorem SliceRange.snapshot_continuous (hr : SliceRange γ (reference γ) r δ C)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw' : 0 < w)
    (Y : ν → ℝ) (S : Finset κ) (v : SliceState L κ ν) (hv : v ∈ localDomain γ r δ L κ ν) :
    Continuous (Function.uncurry (fun z : (Fin L → ℝ) × ℝ =>
      snapshotMatrix γ H₀ φ w z.1 Y S z.2 v)) := by
  have hj : Continuous (fun z : ((Fin L → ℝ) × ℝ) × ℝ => ((z.1.1,z.1.2,v),z.2)) :=
    (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_const)).prodMk continuous_snd
  have hz := (hr.matrix_continuousOn hg hc hφ hw' Y S le_rfl).comp_continuous hj
    (fun _ => ⟨⟨hv.1,hv.2⟩,mem_univ _⟩)
  exact hz

theorem SliceRange.columns_continuous (hr : SliceRange γ (reference γ) r δ C)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw' : 0 < w)
    (Y : ν → ℝ) (S : Finset κ) (v : SliceState L κ ν) (hv : v ∈ localDomain γ r δ L κ ν)
    (i : Labels (Fin L) κ ν) :
    Continuous (fun z : (Fin L → ℝ) × ℝ => snapshotColumns γ H₀ φ w z.1 Y S z.2 v i) := by
  obtain ⟨M,_,hM⟩ := hr.inverse_bound
  let A := fun z : (Fin L → ℝ) × ℝ => snapshotMatrix γ H₀ φ w z.1 Y S z.2 v
  have hA : Continuous (Function.uncurry A) := hr.snapshot_continuous hg hc hφ hw' Y S v hv
  have hZ (q : (Fin L → ℝ) × ℝ) := hM hc hφ hw' q.1 Y S q.2 v hv.1 hv.2
  have hu (q x) : IsUnit (A q x) := (hZ q x).1
  have hz (q x) : ‖A q x‖ ≤ M := (hZ q x).2.1
  have hi (q x) : ‖(A q x)⁻¹‖ ≤ M := (hZ q x).2.2
  have hp (a) := leafShape_translate hφ (pow_pos hw' 5) a
  rcases i with (l|i)|k
  · exact principalColumn_continuous hg hA hu hz hi (-1)
      (p := fun z => groupWeight H₀ w z.1 z.2) (groupWeight_continuous hc w)
      (fun i => max (v.2.1 (la i)) 0) (fun i x => leafShape φ (w^5) (x-v.1.1 i))
      (fun i => (hp _).2.2.2.1) (fun i => (hp _).2.1) l
  · simp only [snapshotColumns,sliceColumns,Sum.elim_inr,Sum.elim_inl]
    by_cases h : i ∈ S
    · simp only [ite_eq_left h]
      exact principalColumn_continuous hg hA hu hz hi 1
        (p := fun _ i j => if i = j then 1 else 0) (fun _ _ => continuous_const)
        (fun i => max (v.2.1 (ld i)) 0) (fun i x => leafShape φ (w^5) (x-v.1.2 i))
        (fun i => (hp _).2.2.2.1) (fun i => (hp _).2.1) i
    · simp only [ite_eq_right h]
      exact ordinaryColumn_continuous hA hu hz hi (hp (v.1.2 i)).2.2.2.1
        (continuous_const (y := gasGenerator γ (-1) 0 (-1)))
  · exact ordinaryColumn_continuous hA hu hz hi
      (leafShape_translate hφ (mul_pos two_pos hw') (Y k)).2.2.2.1
      (continuous_const (y := gasGenerator γ 0 (-1) 0))

end Glass.LeafTable
