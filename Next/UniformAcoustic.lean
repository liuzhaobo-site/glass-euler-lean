import Next.PassiveSlice

open Set
namespace Glass

/-- The coarse estimate has no flight or freshness hypothesis. -/
theorem uniform_acoustic {γ : ℝ} (hg : 1 < γ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ι : Type} [Fintype ι]
      (x : ι → ℝ) (f : ι → SliceFront)
      {a b A V : ℝ}, 0 ≤ A → 0 ≤ V → V ≤ 1 →
    (∀ i, (f i).Small γ V) →
    (∑ i, (((f i).deltaState γ).2.1 - ((f i).deltaState γ).1)) = 0 →
    (∑ i, (|(f i).left|+|(f i).right|)) ≤ A →
    (∑ i, (f i).extra) ≤ A →
    (⨆ y ∈ Icc a b, ENNReal.ofReal ‖acousticSlice γ x f y‖) +
      eVariationOn (acousticSlice γ x f) (Icc a b) ≤ ENNReal.ofReal (D*A) := by
  obtain ⟨C,hC,H⟩ := SliceFront.channels hg
  refine ⟨20*(C+2),by positivity,?_⟩
  intro ι _ x f a b A V hA hV hv hs hz htot haux
  have hB : A ≤ (C+2)*A*1 := by
    linarith only [hA, mul_nonneg hC.le hA]
  rw [← mul_one (20 * (C+2) * A)]
  refine passive_sum x (fun i => ((f i).deltaState γ).1)
    (fun i => ((f i).deltaState γ).2.1) (fun i => (f i).left)
    (fun i => (f i).right) (fun i => (f i).cost C V)
    (C := C+2) (A := A) (V := 1) hz (fun i => H hV hv _ (hs i)) ?_ ?_ ?_
  · unfold SliceFront.cost
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left htot (mul_nonneg hC.le hV),
      mul_le_mul_of_nonneg_left hv (mul_nonneg hC.le hA),haux]
  · refine le_trans ?_ (htot.trans hB)
    apply Finset.sum_le_sum
    intro i _
    split
    · simp
    · exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  · refine le_trans ?_ (htot.trans hB)
    apply Finset.sum_le_sum
    intro i _
    split
    · simp
    · exact add_nonneg (abs_nonneg _) (abs_nonneg _)

end Glass

