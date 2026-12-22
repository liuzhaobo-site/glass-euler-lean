import Next.RateRegular

/-! §§7.3, 8.4. A fixed spatial selector imposes no continuity requirement
in the spatial variable of the integrand. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H c b : ℝ} {N n : ℕ} {σ : Order H N n}
    {H₀ : ℝ → ℝ} {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

variable {X : Type*} [TopologicalSpace X] {s : Set X}

def PairsContinuousOn (q : X → CellPairs H N n) (s : Set X) : Prop :=
  (∀ l i, ContinuousOn (fun x => (q x).ad l i) s) ∧
  (∀ l r, ContinuousOn (fun x => (q x).ak l r) s) ∧
  (∀ r i, ContinuousOn (fun x => (q x).kd r i) s)

theorem pairBook_continuousOn (hN : 0 < N) (f : CellPairField c b σ)
    (j : LaunchBatch H N) (P : CutPattern (count H N n)) (p : X → Branch c b σ)
    (y : X → LaunchWeights N (TrialLabels H N n)) (t : X → ℝ) (v : X → EState H N n)
    (z : ℝ) (hy : ∀ d i, ContinuousOn (fun x => y x d i) s)
    (ht : ∀ x ∈ s, t x ∈ Icc 0 H)
    (hq : ∀ d, PairsContinuousOn (fun x => f j P (p x) (y x) (t x) (v x) d z) s)
    (i : FieldLabel H N n) :
    ContinuousOn (fun x => (pairBook hN f j P (p x) (y x) (t x) (v x) z).rate i) s := by
  let d := destination hN z
  by_cases hz : z ∈ meshCell 0 N d.val
  · rw [continuousOn_iff_continuous_domRestrict]
    let q := fun x : s => f j P (p x) (y x) (t x) (v x) d z
    have hc := routed_rate_continuous σ j d (y := fun x : s => y x) (q := q)
      (fun a => continuousOn_iff_continuous_domRestrict.mp (hy d a))
      (fun l a => continuousOn_iff_continuous_domRestrict.mp ((hq d).1 l a))
      (fun l r => continuousOn_iff_continuous_domRestrict.mp ((hq d).2.1 l r))
      (fun r a => continuousOn_iff_continuous_domRestrict.mp ((hq d).2.2 r a))
    have he : s.domRestrict (fun x => (pairBook hN f j P (p x) (y x) (t x) (v x) z).rate i) =
        fun x : s => (routedBook σ j (y x) d (q x)).rate i := by
      funext x
      simp only [Set.domRestrict_apply,pairBook,routedField,trimPairs]
      rw [ite_eq_left hz,ite_eq_left (ht x x.property)]
    rw [he]
    exact (continuous_apply i).comp hc
  · refine (continuousOn_const (c := (0:ℝ))).congr fun x _ => ?_
    unfold pairBook routedField
    rw [ite_eq_right hz]
    exact (routedBook_silent σ j (y x) d).rates.2.2.2 i

end Glass.LeafTable
