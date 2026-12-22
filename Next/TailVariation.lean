import Next.VertexVariation

open Set
namespace Glass

variable {ι : Type*} [Fintype ι]

noncomputable def leftTailSum (x w : ι → ℝ) (y : ℝ) : ℝ :=
  ∑ i, if x i ≤ y then w i else 0

theorem left_tail_bound (x w e : ι → ℝ) {a b : ℝ}
    (he : ∀ i, 0 ≤ e i) (h : ∀ i, x i ≤ b → |w i| ≤ e i) :
    (∀ y ∈ Icc a b, |leftTailSum x w y| ≤ ∑ i, e i) ∧
      eVariationOn (leftTailSum x w) (Icc a b) ≤ ENNReal.ofReal (∑ i, e i) := by
  let v := fun i => if x i ≤ b then w i else 0
  have hv : (∑ i, |v i|) ≤ ∑ i, e i := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : x i ≤ b
    · exact (congrArg abs (show v i = w i from ite_eq_left hi)).trans_le (h i hi)
    · simpa only [v,ite_eq_right hi,abs_zero] using he i
  have hf : EqOn (leftTailSum x w) (leftTailSum x v) (Icc a b) := by
    intro y hy
    unfold leftTailSum
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i ≤ y
    · simp [v,hi,hi.trans hy.2]
    · simp [hi]
  obtain ⟨ha,ht⟩ := vertex_variation x v
  refine ⟨fun y hy => (congrArg abs (hf hy)).trans_le ((ha y).trans hv),?_⟩
  rw [eVariationOn.congr hf]
  exact (eVariationOn.mono _ (subset_univ _)).trans (ht.trans (ENNReal.ofReal_le_ofReal hv))

/-- With zero total weight the left cumulative function is the negative
strict right tail. In particular no bound at the left endpoint is needed. -/
theorem right_tail_bound (x w e : ι → ℝ) {a b : ℝ}
    (hz : ∑ i, w i = 0) (he : ∀ i, 0 ≤ e i)
    (h : ∀ i, a < x i → |w i| ≤ e i) :
    (∀ y ∈ Icc a b, |leftTailSum x w y| ≤ ∑ i, e i) ∧
      eVariationOn (leftTailSum x w) (Icc a b) ≤ ENNReal.ofReal (∑ i, e i) := by
  let v := fun i => if a < x i then w i else 0
  have hv : (∑ i, |v i|) ≤ ∑ i, e i := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : a < x i
    · exact (congrArg abs (show v i = w i from ite_eq_left hi)).trans_le (h i hi)
    · simpa only [v,ite_eq_right hi,abs_zero] using he i
  have hf : EqOn (leftTailSum x w) (fun y => leftTailSum x v y - ∑ i, v i) (Icc a b) := by
    intro y hy
    calc
      leftTailSum x w y = leftTailSum x w y - ∑ i, w i := by rw [hz,sub_zero]
      _ = leftTailSum x v y - ∑ i, v i := by
        unfold leftTailSum
        rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases le_or_gt (x i) y with hi|hi
        · simp [hi]
        · simp [v,hy.1.trans_lt hi]
  constructor
  · intro y hy
    rw [show leftTailSum x w y = leftTailSum x v y - ∑ i, v i from hf hy,
      leftTailSum,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hv)
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : x i ≤ y <;> simp [hi]
  have hshift : eVariationOn (fun y => leftTailSum x v y - ∑ i, v i) (Icc a b) =
      eVariationOn (leftTailSum x v) (Icc a b) := by
    simp only [eVariationOn,edist_eq_enorm_sub,sub_sub_sub_cancel_right]
  rw [eVariationOn.congr hf,hshift]
  exact (eVariationOn.mono _ (subset_univ _)).trans
    ((vertex_variation x v).2.trans (ENNReal.ofReal_le_ofReal hv))

end Glass
