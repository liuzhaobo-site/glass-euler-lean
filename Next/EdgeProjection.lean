import Next.VertexCut
import Next.VertexVariation

namespace Glass

variable {ι : Type*} [Fintype ι]

/-- Signed projections of oriented edges, with right-continuous endpoint values. -/
noncomputable def edgeGain (dst : ι → ι) (x w : ι → ℝ) (y : ℝ) : ℝ :=
  ∑ i, ((if x i ≤ y then w i else 0) - (if x (dst i) ≤ y then w i else 0))

private theorem edge_step (a b w y : ℝ) (h : w ≠ 0 → a ≤ b) :
    (if a ≤ y then w else 0) - (if b ≤ y then w else 0) =
      (Set.Ico a b).indicator (fun _ => w) y := by
  by_cases hw : w = 0
  · simp [Set.indicator,hw]
  by_cases hb : b ≤ y
  · simp [Set.indicator,hb,(h hw).trans hb,hb.not_gt]
  · simp [Set.indicator,hb,lt_of_not_ge hb]

theorem edgeGain_forward (dst : ι → ι) (x w : ι → ℝ)
    (h : ∀ i, w i ≠ 0 → x i ≤ x (dst i)) (y : ℝ) :
    edgeGain dst x w y = ∑ i, (Set.Ico (x i) (x (dst i))).indicator (fun _ => w i) y := by
  exact Finset.sum_congr rfl fun i _ => edge_step _ _ _ _ (h i)

theorem edgeGain_backward (dst : ι → ι) (x w : ι → ℝ)
    (h : ∀ i, w i ≠ 0 → x (dst i) ≤ x i) (y : ℝ) :
    edgeGain dst x w y = -(∑ i, (Set.Ico (x (dst i)) (x i)).indicator (fun _ => w i) y) := by
  unfold edgeGain
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← edge_step _ _ _ _ (h i),neg_sub]

variable [DecidableEq ι]

theorem edgeGain_eq (dst : ι → ι) (x w : ι → ℝ) (y : ℝ) :
    edgeGain dst x w y = ∑ i, if x i ≤ y then w i - inFlow dst w i else 0 := by
  let v := fun j => if x (dst j) ≤ y then w j else 0
  have he (i : ι) : inFlow dst v i = if x i ≤ y then inFlow dst w i else 0 := by
    unfold inFlow
    by_cases hi : x i ≤ y
    · rw [ite_eq_left hi]
      refine Finset.sum_congr rfl fun j hj => ?_
      unfold v
      rw [(Finset.mem_filter.mp hj).2,ite_eq_left hi]
    · rw [ite_eq_right hi]
      refine Finset.sum_eq_zero fun j hj => ?_
      unfold v
      rw [(Finset.mem_filter.mp hj).2,ite_eq_right hi]
  have hi := (inFlow_sum dst v).symm
  simp_rw [he] at hi
  unfold edgeGain
  rw [Finset.sum_sub_distrib]
  change (∑ i, if x i ≤ y then w i else 0) - (∑ j, v j) = _
  rw [hi,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : x i ≤ y <;> simp [h]

/-- The vertex imbalance controls both the amplitude and total variation
of the signed edge projection, even when several locations coincide. -/
theorem edge_projection (dst : ι → ι) (x w : ι → ℝ) :
    (∀ y, |edgeGain dst x w y| ≤ ∑ i, |w i - inFlow dst w i|) ∧
      eVariationOn (edgeGain dst x w) Set.univ ≤
        ENNReal.ofReal (∑ i, |w i - inFlow dst w i|) := by
  rw [funext (edgeGain_eq dst x w)]
  exact vertex_variation x (fun i => w i - inFlow dst w i)

end Glass
