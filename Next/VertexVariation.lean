import Next.ScalarTVAdd

open Set
namespace Glass

private theorem vertex_jump_variation (x w : ℝ) :
    eVariationOn (fun y : ℝ => if x ≤ y then w else 0) univ ≤ ENNReal.ofReal |w| := by
  let φ (y : ℝ) : ℕ := if x ≤ y then 1 else 0
  let g (n : ℕ) : ℝ := if n = 0 then 0 else w
  have hm : MonotoneOn φ univ := by
    intro a _ b _ hab
    by_cases ha : x ≤ a
    · simp [φ,ha,ha.trans hab]
    · simp [φ,ha]
  have hs : MapsTo φ univ {0,1} := by
    intro y _
    unfold φ
    split <;> simp
  have he : (fun y : ℝ => if x ≤ y then w else 0) = g ∘ φ := by
    funext y
    by_cases h : x ≤ y <;> simp [g,φ,h]
  rw [he]
  refine (eVariationOn.comp_le_of_monotoneOn g φ hm hs).trans ?_
  rw [eVariationOn.pair, edist_comm, edist_dist, Real.dist_eq]
  simp [g]

/-- The right-continuous cumulative projected vertex weights. No ordering
or distinctness of projected locations is required. -/
theorem vertex_variation {ι : Type*} [Fintype ι] (x w : ι → ℝ) :
    let f := fun y => ∑ i, if x i ≤ y then w i else 0
    (∀ y, |f y| ≤ ∑ i, |w i|) ∧ eVariationOn f Set.univ ≤ ENNReal.ofReal (∑ i, |w i|) := by
  classical
  intro f
  constructor
  · intro y
    unfold f
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    split
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg _
  suffices ∀ s : Finset ι,
      eVariationOn (fun y => ∑ i ∈ s, if x i ≤ y then w i else 0) univ ≤
        ENNReal.ofReal (∑ i ∈ s, |w i|) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [eVariationOn]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [ENNReal.ofReal_add (abs_nonneg _) (Finset.sum_nonneg fun j _ => abs_nonneg (w j))]
    exact (scalar_tv_add _ _ _).trans (add_le_add (vertex_jump_variation (x i) (w i)) ih)

end Glass
