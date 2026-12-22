import Next.MatchedGraph
import Next.MovingProjection

namespace Glass.EntropyRows

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Only a nonzero weight on a positive-length projection matters. -/
def MovingMatch (P : EntropyRows) (A : ShockGraph ι) (D : ShockGraph κ) : Prop :=
  ∃ e : {i // P.strength i ≠ 0 ∧ P.startX i ≠ P.endX i} ≃ {j // graphMass A D j ≠ 0 ∧ graphStart A D j ≠ graphEnd A D j}, ∀ i,
    P.startX i.val = graphStart A D (e i).val ∧
    P.endX i.val = graphEnd A D (e i).val ∧
    P.strength i.val = graphMass A D (e i).val

theorem moving_graph_eq {P : EntropyRows} {A : ShockGraph ι} {D : ShockGraph κ}
    (h : P.MovingMatch A D) (γ z : ℝ) :
    P.deposited γ z = A.gain γ z + D.gain γ z := by
  obtain ⟨e,he⟩ := h
  rw [deposited_eq,movingSteps_eq γ _ _ _ (graphStart A D) (graphEnd A D)
    (graphMass A D) e he]
  unfold weightedSteps
  rw [Fintype.sum_sum_type]
  rfl

end Glass.EntropyRows

