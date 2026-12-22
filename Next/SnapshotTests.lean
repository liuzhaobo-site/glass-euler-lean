import Next.RowTests
import Next.RowRange
import Next.SlicePairs

/-! §§7.3,8.4. Uniform row tests for the ODE at arbitrary points of the
mass region, before any evolution is available. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H c b : ℝ} {N n : ℕ} {σ : Order H N n}
    {H₀ : ℝ → ℝ} {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

variable {γ V : ℝ} {φ : ℝ → ℝ}

private theorem snapshot_input {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    (γ w t : ℝ) (H₀ φ : ℝ → ℝ) (Z : Fin L → ℝ) (Y : ν → ℝ)
    (S : Finset κ) (v : SliceState L κ ν) (A : ℝ → GasMatrix)
    (p : κ → ℝ) (hp : ∀ i ∈ S, p i = 0) (i : κ) :
    let M := sliceColumns γ H₀ φ w Z Y S t v A
    let ψ := fun (a : Labels (Fin L) κ ν) x => leafShape φ (widthAt w a) (x-centreAt Y v a)
    M (ld i) = ordinaryColumn A (ψ (ld i)) (gasGenerator γ (-1) 0 (-1)) ∨
    (p i = 0 ∧ M (ld i) = principalColumn γ 1 A
      (fun i j => if i = j then 1 else 0) (fun i => max (v.2.1 (ld i)) 0) (ψ ∘ ld) i) := by
  dsimp only [sliceColumns,ld,Sum.elim_inl,Sum.elim_inr]
  by_cases hi : i ∈ S
  · right
    rw [ite_eq_left hi]
    exact ⟨hp i hi,rfl⟩
  · left
    rw [ite_eq_right hi]
    rfl

private theorem snapshot_columns_aux {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    {w : ℝ} (hw : 0 < w)
    (P : CrossingBook (Fin L) κ ν) (S : Finset κ) (Y₀ : ν → ℝ)
    (hP : FullSplit P.w) (hf : ∀ l i, P.D l i = 0 ∨ P.D l i = 1)
    (hp : ∀ i ∈ S, P.w i = 0) (Z : Fin L → ℝ) (t : ℝ) (v : SliceState L κ ν)
    (A : ℝ → GasMatrix) (hv : positiveTotal v.2.1 ≤ 2*V) :
    P.Columns γ V A (sliceColumns γ H₀ φ w Z Y₀ S t v A) := by
  let a := fun l => max (v.2.1 (la l)) 0
  let m := fun i => max (v.2.1 (ld i)) 0
  let ψ := fun (i : Labels (Fin L) κ ν) x => leafShape φ (widthAt w i) (x-centreAt Y₀ v i)
  have hψ (i : Labels (Fin L) κ ν) := leafShape_translate hφ (widthAt_pos hw i) (centreAt Y₀ v i)
  rw [positiveTotal,Fintype.sum_sum_type,Fintype.sum_sum_type] at hv
  have hk : 0 ≤ ∑ k : ν, max (v.2.1 (lk k)) 0 :=
    Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hab : (∑ l, a l) + ∑ i, m i ≤ 2*V :=
    (le_add_of_nonneg_right hk).trans hv
  have ha : (∑ l, a l) ≤ 2*V :=
    (le_add_of_nonneg_right (Finset.sum_nonneg (f := m) fun _ _ => le_max_right _ _)).trans hab
  have hd : (∑ i, m i) ≤ 2*V :=
    (le_add_of_nonneg_left (Finset.sum_nonneg (f := a) fun _ _ => le_max_right _ _)).trans hab
  refine CrossingBook.Columns.of_integrals hg
    hP hf
    (groupWeight H₀ w Z t) a m ψ ?_ (fun _ => le_max_right _ _) ha
    (fun _ => le_max_right _ _) hd (fun i => (hψ i).2.2.2.1) (fun i => (hψ i).2.1)
    (fun i => (hψ i).2.2.2.2) (fun _ => rfl) ?_ (fun _ => rfl)
  · intro l i
    unfold groupWeight cutArray
    split
    · exact right_mem_Icc.mpr zero_le_one
    · exact cutWeight_range hc _ _ _
  · exact snapshot_input γ w t H₀ φ Z Y₀ S v A P.w hp

theorem snapshot_columns (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (σ : Order H N n) (j : LaunchBatch H N) (u : EState H N n)
    (d : Fin (10*N)) (Z : Fin (count H N n) → ℝ) (t : ℝ) (v : EState H N n)
    (A : ℝ → GasMatrix) (hv : positiveTotal v.2.1 ≤ 2*V) :
    (routedBook σ j (atLaunch H₀ hw j u) d CellPairs.zero).Columns γ V A
      (sliceColumns γ H₀ φ (meshWidth 0 N) Z (meshCenter N) (principalSet H N n) t v A) := by
  let T := TrialLabels.table H N n
  refine snapshot_columns_aux hg hc hφ hw.1 (routedBook σ j (atLaunch H₀ hw j u) d CellPairs.zero)
    (principalSet H N n) (meshCenter N) (T.fullSplit hc hw hf j d (Y (readIndex H N n) u))
    ?_ ?_ Z t v A hv
  · intro l i
    simp only [routedBook,assignedFlag]
    split <;> simp
  · intro i hi
    apply T.weights_zero hw j d (Y (readIndex H N n) u) i
    rintro ⟨k,rfl⟩
    exact (T.candidate_spec hw j _ k).1 hi

theorem RowRange.snapshot_tests {R δ C K D : ℝ}
    (hr : RowRange γ R δ C K D)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (σ : Order H N n) (j : LaunchBatch H N) (u : EState H N n)
    (d : Fin (10*N)) (Z : Fin (count H N n) → ℝ) (t : ℝ) (v : EState H N n)
    (hv : positiveTotal v.2.1 ≤ δ)
    (hm : v.2.2 ∈ Metric.closedBall (stateMatrix γ (reference γ)) R) :
    let w := meshWidth 0 N
    let Y₀ := meshCenter N
    let S := principalSet H N n
    let A := fun z => stateMatrix γ (sliceProfile γ H₀ φ w Z Y₀ S t v z)
    RowTests (stateMatrix γ (reference γ) 0 0)
      (routedBook σ j (atLaunch H₀ hw j u) d CellPairs.zero)
      (sliceColumns γ H₀ φ w Z Y₀ S t v A) := by
  intro w Y₀ S A
  obtain ⟨V,_,hV,_,_,hz⟩ := hr.tests
  have ha := (hr.estimates hc hφ hw.1 Z Y₀ S t v δ hv le_rfl hm).2.2.2
  exact RowTests.of_columns hg (Real.exp_pos _)
    (snapshot_columns hg hc hφ hf σ j u d Z t v A (hv.trans hV))
    (hz _ (continuous_iff_continuousAt.mpr fun x => (ha.slice.1 x).continuousAt)
      (hr.matrix_near hc hφ hw.1 Z Y₀ S t v hv le_rfl hm)).1

end Glass.LeafTable
