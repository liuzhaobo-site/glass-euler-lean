import Next.ProjectionBijection

namespace Glass

private theorem zero_stationary {ι : Type*} [Fintype ι] (γ : ℝ)
    (x y w : ι → ℝ) (z : ℝ) :
    weightedSteps γ x y w z =
      weightedSteps γ x y (fun i => if x i = y i then 0 else w i) z := by
  unfold weightedSteps
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : x i = y i <;> simp [h]

private noncomputable def movingEquiv {ι : Type*} (x y w : ι → ℝ) :
    {i // (if x i = y i then 0 else w i) ≠ 0} ≃ {i // w i ≠ 0 ∧ x i ≠ y i} :=
  Equiv.subtypeEquivRight fun i => by
    by_cases h : x i = y i <;> simp [h]

/-- A stationary segment contributes the indicator of the empty interval.
Only moving nonzero segments need to be paired across the two lists. -/
theorem movingSteps_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (γ : ℝ)
    (x y w : ι → ℝ) (a b v : κ → ℝ)
    (e : {i // w i ≠ 0 ∧ x i ≠ y i} ≃ {j // v j ≠ 0 ∧ a j ≠ b j})
    (h : ∀ i, x i.val = a (e i).val ∧ y i.val = b (e i).val ∧ w i.val = v (e i).val)
    (z : ℝ) : weightedSteps γ x y w z = weightedSteps γ a b v z := by
  rw [zero_stationary γ x y w, zero_stationary γ a b v]
  refine weightedSteps_eq γ x y _ a b _
    (((movingEquiv x y w).trans e).trans (movingEquiv a b v).symm) ?_ z
  intro i
  let k := movingEquiv x y w i
  refine ⟨(h k).1, (h k).2.1, ?_⟩
  change (if x k.val = y k.val then 0 else w k.val) =
    (if a (e k).val = b (e k).val then 0 else v (e k).val)
  rw [ite_eq_right k.property.2, ite_eq_right (e k).property.2, (h k).2.2]

end Glass
