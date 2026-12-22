import Next.ReadPairs

/-! §8.4. A continuous state trace for evaluating the matrix columns
and pair coefficients on the closed time slab. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator NNReal Classical Topology
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H : ℝ} {N n : ℕ} {v : ℝ → EState H N n}

def clippedState (hH : 0 ≤ H) (v : ℝ → EState H N n) (t : ℝ) :=
  v (slabTime hH t)

theorem clippedState_eq (hH : 0 ≤ H) (v : ℝ → EState H N n) {t : ℝ} (ht : t ∈ Icc 0 H) :
    clippedState hH v t = v t := by
  simp only [clippedState,slabTime,min_eq_right ht.2,max_eq_right ht.1]

private theorem band_clip {ε : ℝ} {X : ℝ → ℝ}
    (h : AcousticBand H ε X) (hH : 0 ≤ H) :
    AcousticBand H ε (fun t => X (slabTime hH t)) := by
  have hi : ∀ᵐ t ∂volume.restrict (Icc 0 H), t ∈ Ioo (0:ℝ) H := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hi,h] with t ht ht'
  obtain ⟨v,hv,hd⟩ := ht'
  refine ⟨v,hv,hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  simp only [slabTime,min_eq_right hs.2.le,max_eq_right hs.1.le]

theorem clippedState_spec {M : ℝ≥0} (hH : 0 ≤ H) (hl : LipschitzOnWith M v (Icc 0 H))
    (ha : AcousticPaths H N n v) :
    Continuous (clippedState hH v) ∧ LipschitzOnWith M (clippedState hH v) (Icc 0 H) ∧
      AcousticPaths H N n (clippedState hH v) := by
  refine ⟨hl.continuousOn.domRestrict.comp (slabTime_continuous hH),?_,
    fun i => band_clip (ha.left i) hH,fun i => band_clip (ha.right i) hH⟩
  intro s hs t ht
  rw [clippedState_eq hH v hs,clippedState_eq hH v ht]
  exact hl hs ht

end Glass.LeafTable
