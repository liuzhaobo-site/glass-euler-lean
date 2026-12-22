import Next.CellRoute

/-! §§7.3,8.4. Read the measurable crossing data for a fixed launch
and cut pattern. Each component is selected from a finite set of cells. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H c b : ℝ} {N n : ℕ} {σ : Order H N n}

def PairMeasurable (f : CellPairField c b σ) : Prop :=
  ∀ j P p y (v : ℝ → EState H N n), Continuous v → ∀ d,
    (∀ l i, Measurable (fun z : ℝ × ℝ => (f j P p y z.1 (v z.1) d z.2).ad l i)) ∧
    (∀ l r, Measurable (fun z : ℝ × ℝ => (f j P p y z.1 (v z.1) d z.2).ak l r)) ∧
    (∀ r i, Measurable (fun z : ℝ × ℝ => (f j P p y z.1 (v z.1) d z.2).kd r i))

private theorem measurable_selected_pair {dest : ℝ → Fin (10*N)} (hd : Measurable dest)
    (q : ℝ × ℝ → Fin (10*N) → CellPairs H N n) (g : CellPairs H N n → ℝ × ℝ)
    (hg : ∀ d, Measurable (fun z => g (q z d))) :
    Measurable (fun z : ℝ × ℝ => g
      (if z.2 ∈ meshCell 0 N (dest z.2).val then q z (dest z.2) else CellPairs.zero)) := by
  let F := fun a : (ℝ × ℝ) × Fin (10*N) =>
    g (if a.1.2 ∈ meshCell 0 N a.2.val then q a.1 a.2 else CellPairs.zero)
  have hf : Measurable F := by
    apply measurable_from_prod_countable_left
    intro d
    simp only [F,apply_ite g]
    have hs : MeasurableSet {z : ℝ × ℝ | z.2 ∈ meshCell 0 N d.val} :=
      (show MeasurableSet (meshCell 0 N d.val) from measurableSet_Icc).preimage measurable_snd
    exact Measurable.ite hs (hg d) measurable_const
  have hpair : Measurable (fun z : ℝ × ℝ => (z,dest z.2)) :=
    measurable_id.prodMk (hd.comp measurable_snd)
  have hh := hf.comp hpair
  simp only [Function.comp_def,F] at hh
  exact hh

theorem PairMeasurable.rows {f : CellPairField c b σ} (h : PairMeasurable f)
    {dest : ℝ → Fin (10*N)} (hd : Measurable dest) :
    ∀ j P p y (v : ℝ → EState H N n), Continuous v →
      MeasurableRows (fun t => routedField dest f j P p y t (v t)) := by
  intro j P p y v hv
  let q := fun (z : ℝ × ℝ) (d : Fin (10*N)) => f j P p y z.1 (v z.1) d z.2
  have hh := h j P p y v hv
  have ha (l i) := measurable_selected_pair hd q (fun z => z.ad l i) (fun d => (hh d).1 l i)
  have hb (l r) := measurable_selected_pair hd q (fun z => z.ak l r) (fun d => (hh d).2.1 l r)
  have hk (r i) := measurable_selected_pair hd q (fun z => z.kd r i) (fun d => (hh d).2.2 r i)
  refine ⟨?_,fun _ _ => measurable_const,?_,?_,
    fun l i => (ha l i).fst,fun l r => (hb l r).fst,fun r i => (hk r i).fst,
    fun l i => (ha l i).snd,fun l r => (hb l r).snd,fun r i => (hk r i).snd⟩
  · intro i
    exact (measurable_of_countable (fun d => y d i)).comp (hd.comp measurable_snd)
  · intro r
    exact (hd.comp measurable_snd) (measurableSet_singleton r)
  · intro r l
    exact (measurable_const (a := σ.symm (comp H N n (r,j)))) (measurableSet_singleton l)

end Glass.LeafTable
