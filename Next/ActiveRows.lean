import Next.CellRoute
import Next.Destination
import Paper.Sections.CorrectionField

/-! §§7–8. Retain all rows on the mesh, also at a vanishing density.
Off the mesh the zero pairs satisfy the inactive equations. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H γ c b : ℝ} {N n : ℕ} {H₀ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {F : FieldRun H N n}
    {t x : ℝ}

def ActiveRows (γ : ℝ) (F : FieldRun H N n) (H₀ : ℝ → ℝ) (t x : ℝ) : Prop :=
  ∃ Tad Tak Tkd, CellRowsAt γ F H₀ (Equiv.refl _) t x
    (meshColumns γ F H₀ (principalSet H N n) t) Tad Tak Tkd
    (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)

theorem inactive_rows (hg : 1 < γ) (hc : IsCutProfile H₀) (hz : Silent (F.P t x)) :
    CellRowsAt γ F H₀ (Equiv.refl _) t x (meshColumns γ F H₀ (principalSet H N n) t)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ => False) (fun _ _ => False) (fun _ _ => False) :=
  ⟨fun l r => cell_correction_field hg hc F.a F.U r l t x,
    fun l i => ⟨False.elim,fun _ => ⟨(hz.1 l i).1,(hz.1 l i).2,rfl⟩⟩,
    fun l r => ⟨False.elim,fun _ => ⟨(hz.2.1 l r).1,(hz.2.1 l r).2,rfl⟩⟩,
    fun r i => ⟨False.elim,fun _ => ⟨(hz.2.2 r i).1,(hz.2.2 r i).2,rfl⟩⟩⟩

theorem mesh_rows_of_active (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hN : 0 < N) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (hplan : ∀ t x, ∃ j : LaunchBatch H N, ∃ v q,
      F.P t x = routedBook σ j (atLaunch H₀ hw j v) (destination hN x) q ∧
      (x ∉ meshCell 0 N (destination hN x).val → q = CellPairs.zero))
    (ha : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x,
      x ∈ meshCell 0 N (destination hN x).val → ActiveRows γ F H₀ t x) :
    MeshRows γ F H₀ (Equiv.refl _) (sortedTag σ)
      (DyadicLabel.indices (TrialLabels.embed H N n)) (principalSet H N n) := by
  filter_upwards [ha] with t ht
  filter_upwards [ht] with x hx
  obtain ⟨j,v,q,hp,hq⟩ := hplan t x
  have hd : (F.P t x).dest = destination hN x := by rw [hp]; rfl
  let T := TrialLabels.table H N n
  refine ⟨?_,?_,?_,?_⟩
  · rw [hp]
    exact T.fullSplit hc hw hr j _ (Y (readIndex H N n) v)
  · intro d hd'
    rw [hp]
    apply T.weights_zero hw j (destination hN x) (Y (readIndex H N n) v) d
    rintro ⟨k,rfl⟩
    exact (T.candidate_spec hw j _ k).1 hd'
  · rw [hp]
    rfl
  · by_cases hy : x ∈ meshCell 0 N (destination hN x).val
    · obtain ⟨A,B,C,he⟩ := hx hy
      exact ⟨A,B,C,_,_,_,he,fun _ => ⟨fun _ _ _ _ => trivial,
        fun _ _ _ _ => trivial,fun _ _ _ _ => trivial⟩,
        fun u hu => ⟨hd.trans (destination_eq hN hu),fun _ => trivial⟩⟩
    · have hzero : Silent (F.P t x) := by
        rw [hp,hq hy]
        exact routedBook_silent _ _ _ _
      refine ⟨_,_,_,_,_,_,inactive_rows hg hc hzero,?_,?_⟩
      · rintro ⟨u,hu⟩
        exact (hy (destination_mem hN hu)).elim
      · intro u hu
        exact (hy (destination_mem hN ((meshCenter_half _ u).mpr hu.le))).elim

end Glass.LeafTable
