import Next.CellRoute
import Paper.Sections.PointEstimates

/-! §7.3. The prescribed launch weights and designation determine the column
hypotheses for (7.6) before the coefficients in any row are known. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ V h₀ δ t x : ℝ} {N n : ℕ} {H₀ : ℝ → ℝ}

theorem routedBook_slice (F : FieldRun H N n) (γ : ℝ) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (σ : Order H N n) (j : LaunchBatch H N) (v : EState H N n)
    (d : Fin (10*N)) (q : CellPairs H N n) (t : ℝ) :
    SliceColumns F.a F.d F.k (routedBook σ j (atLaunch H₀ hw j v) d q)
      γ t (fun y => stateMatrix γ (F.U t y)) (meshColumns γ F H₀ (principalSet H N n) t) := by
  let T := TrialLabels.table H N n
  refine ⟨T.fullSplit hc hw hr j d (Y (readIndex H N n) v),?_,
    groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0) t,?_,?_,?_,fun _ => rfl⟩
  · intro l i
    simp only [routedBook,assignedFlag]
    split <;> simp
  · intro l m
    unfold groupWeight cutArray
    split
    · exact right_mem_Icc.mpr zero_le_one
    · exact cutWeight_range hc _ _ _
  · intro l
    simp only [meshColumns,la,Sum.elim_inl]
    congr 1
  · intro i
    by_cases hi : i ∈ principalSet H N n
    · right
      refine ⟨?_,by simp [meshColumns,ld,hi]⟩
      apply T.weights_zero hw j d (Y (readIndex H N n) v) i
      rintro ⟨k,rfl⟩
      exact (T.candidate_spec hw j _ k).1 hi
    · left
      simp [meshColumns,ld,hi]

theorem routedBook_geometry (F : FieldRun H N n) (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (σ : Order H N n) (j : LaunchBatch H N) (v : EState H N n)
    (d : Fin (10*N)) (q : CellPairs H N n) (ht : t ∈ Icc 0 H)
    (hm : BookMotion F.a F.d F.k γ (reference γ) F.U F.A F.v F.m F.R)
    (hb : bandsMass F.a F.d F.k t ≤ 2*V) (hδ : 2*V ≤ δ)
    (hz : ColumnControl γ V h₀ (fun y => stateMatrix γ (F.U t y)))
    (hx : stateMatrix γ (F.U t x) 0 0 ∈ Icc (h₀/2) (2*h₀)) :
    (routedBook σ j (atLaunch H₀ hw j v) d q).Geometry γ h₀ δ
      (stateMatrix γ (F.U t x) 0 0) V (fun y => stateMatrix γ (F.U t y))
      (fun i => bandsQ F.a F.d F.k t i x) (F.m t) (F.R t)
      (meshColumns γ F H₀ (principalSet H N n) t) :=
  hm.geometry hg ht hδ hb hz hx
    ((routedBook_slice F γ hc hw hr σ j v d q t).columns hg ht hb)

end Glass.LeafTable
