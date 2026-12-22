import Next.RetainedCubic

open Set
namespace Glass

noncomputable def weightedSteps {ι : Type*} [Fintype ι] (γ : ℝ)
    (x y w : ι → ℝ) (z : ℝ) : ℝ :=
  ∑ i, (Ico (min (x i) (y i)) (max (x i) (y i))).indicator (fun _ => jump γ (w i)) z

private theorem weightedSteps_support {ι : Type*} [Fintype ι] (γ : ℝ)
    (x y w : ι → ℝ) (z : ℝ) :
    weightedSteps γ x y w z = ∑ i : {i // w i ≠ 0},
      (Ico (min (x i.val) (y i.val)) (max (x i.val) (y i.val))).indicator
        (fun _ => jump γ (w i.val)) z := by
  symm
  unfold weightedSteps
  apply Fintype.sum_of_injective (fun i : {i // w i ≠ 0} => i.val) Subtype.val_injective
  · intro i hi
    have hw : w i = 0 := by
      by_contra h
      exact hi ⟨⟨i,h⟩,rfl⟩
    simp [hw]
  · exact fun _ => rfl

/-- Reindex the nonzero shock segments without matching artificial
zero-weight labels on the two sides. -/
theorem weightedSteps_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (γ : ℝ)
    (x y w : ι → ℝ) (a b v : κ → ℝ)
    (e : {i // w i ≠ 0} ≃ {j // v j ≠ 0})
    (h : ∀ i, x i.val = a (e i).val ∧ y i.val = b (e i).val ∧ w i.val = v (e i).val)
    (z : ℝ) : weightedSteps γ x y w z = weightedSteps γ a b v z := by
  rw [weightedSteps_support, weightedSteps_support]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  simp only [(h i).1, (h i).2.1, (h i).2.2]

end Glass
