import Next.RowTests
import Next.RowRegular
import Next.ClipTarget
import Next.PairRateContinuous

/-! §8.4. Vary launch weights without changing the flag or payer. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H c b : ℝ} {N n : ℕ} {σ : Order H N n}
    {H₀ : ℝ → ℝ} {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

theorem chosen_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X} {h : ℝ}
    (σ : Order H N n) (j : LaunchBatch H N) (d : Fin (10*N))
    (y : X → LaunchWeights N (TrialLabels H N n)) (w : X → ℝ)
    (q v : X → FieldLabel H N n → ℝ) (R M : X → FieldLabel H N n → GasMatrix)
    (U : X → Fin (count H N n) → Fin (10*N) → GasMatrix)
    (hy : ∀ i, ContinuousOn (fun x => y x d i) s)
    (hm : ∀ i, ContinuousOn (fun x => M x i) s)
    (ht : ∀ i a, ContinuousOn (fun x => mixB (w x) (q x) (v x) (R x) i a) s)
    (hu : ∀ l r, ContinuousOn (fun x => U x l r) s)
    (hn : ∀ x ∈ s, RowTests h (routedBook σ j (y x) d CellPairs.zero) (M x)) :
    PairsContinuousOn (fun x => chosenPairs (routedBook σ j (y x) d CellPairs.zero)
      (w x) (q x) (v x) (R x) (M x) (U x)) s := by
  let P := fun x => routedBook σ j (y x) d CellPairs.zero
  have ho : ContinuousOn (fun x => sumColumn (M x) (P x).send) s := by
    simp only [CrossingBook.send,send_column]
    exact continuousOn_finsetSum _ fun a _ => (hy a).smul (hm (ld a))
  let D := assignedFlag (sortedTag σ) (DyadicLabel.indices (TrialLabels.embed H N n))
  refine ⟨?_,?_,?_⟩
  · intro l i
    exact rowChoice_continuousOn (D l i) (hm (la l)) ho (hm (ld i)) (hm (lk d))
      (ht (la l) (ld i)) (fun x hx => (hn x hx).ad l i)
  · intro l r
    exact rowChoice_continuousOn 0 (hm (la l)) ho ho (hm (lk r))
      (clipTarget_continuous.comp_continuousOn ((ht (la l) (lk r)).prodMk (hu l r)))
      (fun x hx => (hn x hx).ak l r)
  · intro r i
    exact rowChoice_continuousOn 0 (hm (la (σ.symm (comp H N n (r,j)))))
      (hm (ld i)) (hm (ld i)) (hm (lk r)) (ht (lk r) (ld i))
      (fun x hx => (hn x hx).kd r i)

end Glass.LeafTable
