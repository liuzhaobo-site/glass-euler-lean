import Next.CellMeasurable
import Next.PairMeasurable
import Next.Destination

/-! §8.4. Sampling reads only times in the closed slab. Setting the
three pair arrays to zero off the slab makes the full book independent
of the choice of extension of the trajectory. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H c b : ℝ} {N n : ℕ} {σ : Order H N n} {H₀ : ℝ → ℝ}

def trimPairs (f : CellPairField c b σ) : CellPairField c b σ :=
  fun j P p y t v d x => if t ∈ Icc 0 H then f j P p y t v d x else CellPairs.zero

def pairBook (hN : 0 < N) (f : CellPairField c b σ) : CellField c b σ :=
  routedField (destination hN) (trimPairs f)

variable {f : CellPairField c b σ}

theorem PairMeasurable.trim (hf : PairMeasurable f) : PairMeasurable (trimPairs f) := by
  intro j P p y v hv d
  obtain ⟨had,hak,hkd⟩ := hf j P p y v hv d
  have hs : MeasurableSet {z : ℝ × ℝ | z.1 ∈ Icc 0 H} := measurable_fst measurableSet_Icc
  have hm (g : CellPairs H N n → ℝ × ℝ)
      (hg : Measurable (fun z : ℝ × ℝ => g (f j P p y z.1 (v z.1) d z.2))) :
      Measurable (fun z : ℝ × ℝ => g (trimPairs f j P p y z.1 (v z.1) d z.2)) := by
    simp only [trimPairs,apply_ite g]
    exact Measurable.ite hs hg measurable_const
  exact ⟨fun l i => hm (fun q => q.ad l i) (had l i),
    fun l r => hm (fun q => q.ak l r) (hak l r),
    fun r i => hm (fun q => q.kd r i) (hkd r i)⟩

theorem pairBook_congr (hH : 0 < H) (H₀ : ℝ → ℝ)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (hN : 0 < N)
    (f : CellPairField c b σ) (u v : Branch c b σ → ℝ → EState H N n)
    (p : Branch c b σ) (huv : EqOn (u p) (v p) (Icc 0 H)) :
    orbitBook hH H₀ hw (pairBook hN f) u p =
      orbitBook hH H₀ hw (pairBook hN f) v p := by
  funext t x
  have he (j : LaunchBatch H N) : u p (launchTime j) = v p (launchTime j) :=
    huv (Ico_subset_Icc_self (launchTime_mem hw.1 j))
  simp only [orbitBook,he,pairBook,routedField,trimPairs]
  by_cases ht : t ∈ Icc 0 H
  · rw [huv ht]
  · simp only [ite_eq_right ht]

theorem PairMeasurable.orbit (hf : PairMeasurable f) (hH : 0 < H) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (hN : 0 < N)
    (u : Branch c b σ → ℝ → EState H N n) (p : Branch c b σ)
    (hu : ContinuousOn (u p) (Icc 0 H)) :
    MeasurableRows (orbitBook hH H₀ hw (pairBook hN f) u p) := by
  let v := fun q t => u q (slabTime hH.le t)
  have hv : Continuous (v p) := hu.domRestrict.comp (slabTime_continuous hH.le)
  have huv : EqOn (u p) (v p) (Icc 0 H) := by
    intro t ht
    simp only [v,slabTime,min_eq_right ht.2,max_eq_right ht.1]
  rw [pairBook_congr hH H₀ hw hN f u v p huv]
  exact orbitBook_measurable hH hc hw (hf.trim.rows (destination_measurable hN)) v p hv

end Glass.LeafTable
