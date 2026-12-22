import Next.CellLaws

/-! §8.4. Read the crossing book along a continuous trajectory. Both
the launch batch and the strict cut pattern switch on measurable sets. -/
noncomputable section
open Set Metric MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem MeasurableRows.select {ι κ ν J : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    [Countable J] (j : ℝ → J) (hj : ∀ i, MeasurableSet {t | j t = i})
    (F : J → ℝ → ℝ → CrossingBook ι κ ν) (hm : ∀ i, MeasurableRows (F i)) :
    MeasurableRows (fun t => F (j t) t) := by
  have sel (Q : CrossingBook ι κ ν → Prop)
      (h : ∀ i, MeasurableSet {z : ℝ × ℝ | Q (F i z.1 z.2)}) :
      MeasurableSet {z : ℝ × ℝ | Q (F (j z.1) z.1 z.2)} := by
    have he : {z : ℝ × ℝ | Q (F (j z.1) z.1 z.2)} =
        ⋃ i, (Prod.fst ⁻¹' {t | j t = i}) ∩ {z : ℝ × ℝ | Q (F i z.1 z.2)} := by
      ext z
      simp
    rw [he]
    exact .iUnion fun i => (measurable_fst (hj i)).inter (h i)
  have num (q : CrossingBook ι κ ν → ℝ)
      (h : ∀ i, Measurable (fun z : ℝ × ℝ => q (F i z.1 z.2))) :
      Measurable (fun z : ℝ × ℝ => q (F (j z.1) z.1 z.2)) :=
    fun s hs => sel (fun P => q P ∈ s) (fun i => h i hs)
  exact ⟨fun i => num (fun P => P.w i) (fun k => (hm k).w i),
    fun l i => num (fun P => P.D l i) (fun k => (hm k).flag l i),
    fun r => sel (fun P => P.dest = r) (fun k => (hm k).cell r),
    fun r l => sel (fun P => P.payer r = l) (fun k => (hm k).payer r l),
    fun l i => num (fun P => P.ad l i) (fun k => (hm k).ad l i),
    fun l r => num (fun P => P.ak l r) (fun k => (hm k).ak l r),
    fun r i => num (fun P => P.kd r i) (fun k => (hm k).kd r i),
    fun l i => num (fun P => P.yad l i) (fun k => (hm k).yad l i),
    fun l r => num (fun P => P.yak l r) (fun k => (hm k).yak l r),
    fun r i => num (fun P => P.ykd r i) (fun k => (hm k).ykd r i)⟩

theorem measurableSet_pattern {L : ℕ} {H₀ : ℝ → ℝ} (hc : IsCutProfile H₀)
    (w : ℝ) (Y : Fin L → ℝ) (P : CutPattern L) :
    MeasurableSet {t : ℝ | pattern H₀ w Y t = P} := by
  have he : {t : ℝ | pattern H₀ w Y t = P} =
      ⋂ i, ⋂ j, {t : ℝ | (0 < groupWeight H₀ w Y t i j ↔ P i j)} := by
    ext t
    simp only [mem_ofPred_eq,mem_iInter,funext_iff,pattern,eq_iff_iff]
  rw [he]
  refine .iInter fun i => .iInter fun j => ?_
  have hm : MeasurableSet {t : ℝ | 0 < groupWeight H₀ w Y t i j} :=
    measurableSet_lt measurable_const (groupWeight_smooth hc w Y i j).continuous.measurable
  by_cases hp : P i j
  · simpa only [hp,iff_true] using hm
  · simpa only [hp,iff_false,compl_ofPred] using hm.compl

namespace LeafTable
variable {H c b : ℝ} {N n : ℕ} {H₀ : ℝ → ℝ} {σ : Order H N n}

theorem measurableSet_batchOf (hH : 0 < H) (hw : 0 < meshWidth 0 N)
    (j : LaunchBatch H N) : MeasurableSet {t | batchOf hH hw t = j} := by
  let j₀ := (launchTime_step hw (left_mem_Ico.mpr hH)).choose
  have he : {t | batchOf hH hw t = j} =
      (Ico 0 H ∩ Ico (launchTime j) (launchTime j + meshWidth 0 N)) ∪
        ((Ico 0 H)ᶜ ∩ {t : ℝ | j₀ = j}) := by
    ext t
    by_cases ht : t ∈ Ico 0 H
    · simp only [mem_ofPred_eq,mem_union,mem_inter_iff,mem_compl_iff,ht,true_and,not_true,
        false_and,or_false,batchOf]
      constructor
      · intro hj
        rw [← hj]
        exact (launchTime_step hw ht).choose_spec
      · exact fun hj => (launchTime_unique hw ht).unique (launchTime_step hw ht).choose_spec hj
    · rw [mem_ofPred_eq,batchOf,dite_eq_right ht]
      simp only [mem_ofPred_eq,mem_union,mem_inter_iff,mem_compl_iff,ht,false_and,
        false_or,not_false_eq_true,true_and,j₀]
  rw [he]
  refine (measurableSet_Ico.inter measurableSet_Ico).union
    (measurableSet_Ico.compl.inter ?_)
  by_cases heq : j₀ = j <;> simp [heq]

theorem orbitBook_measurable (hH : 0 < H) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) {B : CellField c b σ}
    (hB : ∀ j P p y (f : ℝ → EState H N n), Continuous f →
      MeasurableRows (fun t => B j P p y t (f t)))
    (u : Branch c b σ → ℝ → EState H N n) (p : Branch c b σ) (hu : Continuous (u p)) :
    MeasurableRows (orbitBook hH H₀ hw B u p) := by
  let Y := leftStart σ p
  let G := fun j P t => B j P p (atLaunch H₀ hw j (u p (launchTime j))) t (u p t)
  refine MeasurableRows.select (batchOf hH hw.1) (measurableSet_batchOf hH hw.1)
    (fun j t => G j (pattern H₀ (meshWidth 0 N) Y t) t) ?_
  intro j
  exact MeasurableRows.select (pattern H₀ (meshWidth 0 N) Y) (measurableSet_pattern hc _ Y)
    (G j) (fun P => hB j P p _ (u p) hu)

end LeafTable
end Glass
