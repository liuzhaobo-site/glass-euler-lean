import Next.PairGeometry

/-! §7.3. The column and field tests at one time use the instantaneous
masses. No bounds on earlier times or on a solution of (7.6) are needed. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ V h₀ δ t x : ℝ}

theorem SliceColumns.columns_current {ι κ ν : Type} [Fintype ι] [Fintype κ]
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : CrossingBook ι κ ν} {Z : ℝ → GasMatrix} {M : Labels ι κ ν → GasMatrix}
    (hs : SliceColumns a d k P γ t Z M) (hg : 1 < γ) (ht : t ∈ Icc 0 H)
    (ha : (∑ l, a.m l t) ≤ 2*V) (hd : (∑ i, d.m i t) ≤ 2*V) :
    P.Columns γ V Z M := by
  obtain ⟨hw,hf,p,hp,hl,hi,hk⟩ := hs
  have hshape := bandsShape_spec a d k t
  exact CrossingBook.Columns.of_integrals hg hw hf p (fun j => a.m j t) (fun j => d.m j t)
    (bandsShape a d k t) hp (fun j => a.pos j t ht) ha (fun j => d.pos j t ht) hd
    (fun n => (hshape n).1) (fun n => (hshape n).2.1) (fun n => (hshape n).2.2) hl hi hk

namespace LeafTable
variable {N n : ℕ} {H₀ : ℝ → ℝ}

theorem routedBook_geometry_slice (F : FieldRun H N n) (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (σ : Order H N n) (j : LaunchBatch H N) (v : EState H N n)
    (d : Fin (10*N)) (q : CellPairs H N n) (ht : t ∈ Icc 0 H)
    (hf : F.R t = spatialField γ F.a F.d H₀ (meshWidth 0 N) (principalSet H N n) t)
    (ha : (∑ l, F.a.m l t) ≤ 2*V) (hd : (∑ i, F.d.m i t) ≤ 2*V)
    (he : F.m t = spatialMass F.a F.d H₀ (meshWidth 0 N) (principalSet H N n) t)
    (hδ : 2*V ≤ δ)
    (hz : ColumnControl γ V h₀ (fun y => stateMatrix γ (F.U t y)))
    (hx : stateMatrix γ (F.U t x) 0 0 ∈ Icc (h₀/2) (2*h₀)) :
    (routedBook σ j (atLaunch H₀ hw j v) d q).Geometry γ h₀ δ
      (stateMatrix γ (F.U t x) 0 0) V (fun y => stateMatrix γ (F.U t y))
      (fun i => bandsQ F.a F.d F.k t i x) (F.m t) (F.R t)
      (meshColumns γ F H₀ (principalSet H N n) t) := by
  have hcol := (routedBook_slice F γ hc hw hr σ j v d q t).columns_current hg ht ha hd
  rw [he,hf]
  refine ⟨hcol.weight,hcol.flag,hx,fun i => (bandsQ_spec F.a F.d F.k ht i).2.1 x,
    ?_,?_,fun _ => rfl,hz,?_,⟨0,0,hcol.out⟩,?_,hcol.stationary⟩
  · intro l
    have hp : ∀ l i, groupWeight H₀ (meshWidth 0 N) (fun j => F.a.X j 0) t l i ∈
        Icc (0:ℝ) 1 := by
      intro l i
      unfold groupWeight cutArray
      split
      · exact right_mem_Icc.mpr zero_le_one
      exact cutWeight_range hc _ _ _
    have hl := blendMass_bounds hp (fun i => F.a.pos i t ht) l
    exact ⟨(abs_of_nonneg hl.1).trans_le (hl.2.trans (ha.trans hδ)),rfl⟩
  · intro i
    refine ⟨?_,rfl⟩
    simp only [spatialMass,ld,Sum.elim_inl,Sum.elim_inr]
    have hi := Finset.single_le_sum (f := fun j => F.d.m j t)
      (fun j _ => F.d.pos j t ht) (Finset.mem_univ i)
    split
    · exact (abs_of_nonneg (F.d.pos i t ht)).trans_le (hi.trans (hd.trans hδ))
    · exact abs_zero.trans_le ((F.d.pos i t ht).trans (hi.trans (hd.trans hδ)))
  · intro l
    obtain ⟨_,hl⟩ := hcol.left l
    exact ⟨_,_,hl⟩
  · intro i
    obtain ⟨_,hi⟩ := hcol.input hg i
    exact ⟨_,_,hi⟩

theorem routedBook_geometry_current (F : FieldRun H N n) (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (σ : Order H N n) (j : LaunchBatch H N) (v : EState H N n)
    (d : Fin (10*N)) (q : CellPairs H N n) (ht : t ∈ Icc 0 H)
    (hm : BookMotion F.a F.d F.k γ (reference γ) F.U F.A F.v F.m F.R)
    (ha : (∑ l, F.a.m l t) ≤ 2*V) (hd : (∑ i, F.d.m i t) ≤ 2*V)
    (he : F.m t = spatialMass F.a F.d H₀ (meshWidth 0 N) (principalSet H N n) t)
    (hδ : 2*V ≤ δ)
    (hz : ColumnControl γ V h₀ (fun y => stateMatrix γ (F.U t y)))
    (hx : stateMatrix γ (F.U t x) 0 0 ∈ Icc (h₀/2) (2*h₀)) :
    (routedBook σ j (atLaunch H₀ hw j v) d q).Geometry γ h₀ δ
      (stateMatrix γ (F.U t x) 0 0) V (fun y => stateMatrix γ (F.U t y))
      (fun i => bandsQ F.a F.d F.k t i x) (F.m t) (F.R t)
      (meshColumns γ F H₀ (principalSet H N n) t) := by
  refine routedBook_geometry_slice F hg hc hw hr σ j v d q ht ?_ ha hd he hδ hz hx
  funext i
  rcases i with (l|i)|r
  · simpa only [he,la,spatialField,Sum.elim_inl] using (hm.left t ht l).2
  · simpa only [he,ld,spatialField,Sum.elim_inl,Sum.elim_inr] using (hm.right t ht i).2
  exact (hm.fixed t ht r).1

end LeafTable
end Glass
