import Next.SwapRate

/-! §§7.3, 8.4. The explicit three rows of (7.6) commute with a
change of sorted chart, including the designated flag and payer. -/
noncomputable section
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H : ℝ} {N n : ℕ}

theorem swap_chosen (σ ρ : Order H N n) (j : LaunchBatch H N)
    (y : LaunchWeights N (TrialLabels H N n)) (d : Fin (10*N))
    (w : ℝ) (q v : FieldLabel H N n → ℝ) (R M : FieldLabel H N n → GasMatrix)
    (U : Fin (count H N n) → Fin (10*N) → GasMatrix) :
    let π := relabel σ ρ
    let e := swapLabel (TrialLabels H N n) (Fin (10*N)) π
    chosenPairs (routedBook ρ j y d CellPairs.zero) w (q ∘ e) (v ∘ e) (R ∘ e)
      (M ∘ e) (U ∘ π) =
      swapPairs π (chosenPairs (routedBook σ j y d CellPairs.zero) w q v R M U) := by
  intro π e
  let P := routedBook σ j y d CellPairs.zero
  let Q := routedBook ρ j y d CellPairs.zero
  have hD (l i) : Q.D l i = P.D (π l) i := swap_flag σ ρ l i
  have hp (r) : π (Q.payer r) = P.payer r := by
    simp [π,relabel,P,Q,routedBook]
  have hout : sumColumn (M ∘ e) Q.send = sumColumn M P.send := by
    simp only [CrossingBook.send,send_column,Function.comp_apply,show ∀ i, e (ld i) = ld i from
      fun _ => rfl,show Q.w = P.w from rfl]
  have ha (l) : e (la l) = la (π l) := rfl
  have hd (i) : e (ld i) = ld i := rfl
  have hk (r) : e (lk r) = lk r := rfl
  have hx : Q.dest = P.dest := rfl
  have hb (i k) : mixB w (q ∘ e) (v ∘ e) (R ∘ e) i k = mixB w q v R (e i) (e k) := rfl
  change chosenPairs Q w (q ∘ e) (v ∘ e) (R ∘ e) (M ∘ e) (U ∘ π) =
    swapPairs π (chosenPairs P w q v R M U)
  simp only [chosenPairs,swapPairs,hD,hout,Function.comp_apply,hb,ha,hd,hk,hp,hx]

end Glass.LeafTable
