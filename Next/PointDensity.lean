import Next.SliceDensityLip

/-! §8.4. Pointwise density estimates at a fixed mesh. The modulus
is allowed to depend on the width, but not on the centres. -/
noncomputable section
open Set
open scoped Matrix.Norms.Operator Classical NNReal
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν] {φ : ℝ → ℝ} {w : ℝ}

theorem leaf_uniform (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {L : ℕ} {κ ν : Type} (i : Labels (Fin L) κ ν),
      (∀ x, |leafShape φ (widthAt w i) x| ≤ K) ∧
      ∀ x y, |leafShape φ (widthAt w i) x - leafShape φ (widthAt w i) y| ≤ K * |x-y| := by
  have one (r : ℝ) (hr : 0 < r) :
      ∃ K : ℝ, 0 ≤ K ∧ (∀ x, |leafShape φ r x| ≤ K) ∧
        ∀ x y, |leafShape φ r x - leafShape φ r y| ≤ K * |x-y| := by
    obtain ⟨B,hB⟩ := (leafShape_compact hφ hr).exists_bound_of_continuous
      (leafShape_smooth hφ r).continuous
    obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
      (leafShape_compact hφ hr) (leafShape_smooth hφ r) (by simp)
    refine ⟨max B K,(NNReal.coe_nonneg K).trans (le_max_right _ _),?_,?_⟩
    · intro x
      rw [← Real.norm_eq_abs]
      exact (hB x).trans (le_max_left _ _)
    · intro x y
      rw [← Real.dist_eq,← Real.dist_eq]
      exact (hK.dist_le_mul x y).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  obtain ⟨A,ha,ha₁,ha₂⟩ := one _ (pow_pos hw 5)
  obtain ⟨B,_,hb₁,hb₂⟩ := one _ (mul_pos two_pos hw)
  refine ⟨max A B,ha.trans (le_max_left _ _),?_⟩
  intro l k n i
  rcases i with i|i
  · exact ⟨fun x => (ha₁ x).trans (le_max_left _ _),
      fun x y => (ha₂ x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩
  · exact ⟨fun x => (hb₁ x).trans (le_max_right _ _),
      fun x y => (hb₂ x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩

theorem sliceQ_point (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : ν → ℝ) (v : SliceState L κ ν), positiveTotal v.2.1 ≤ 1 →
      ∀ i x, |sliceQ φ w Y v i x| ≤ K ∧
        ∀ v' : SliceState L κ ν, |sliceQ φ w Y v i x - sliceQ φ w Y v' i x| ≤ K * dist v v' := by
  obtain ⟨A,hA,h⟩ := leaf_uniform hφ hw
  refine ⟨A+A,by positivity,?_⟩
  intro Y v hv i x
  let m := max (v.2.1 i) 0
  let m' := fun u : SliceState L κ ν => max (u.2.1 i) 0
  let f := fun u => leafShape φ (widthAt w i) (x-centreAt Y u i)
  have hm : |m| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ m from le_max_right _ _)]
    exact (Finset.single_le_sum (f := fun j => max (v.2.1 j) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ i)).trans hv
  refine ⟨?_,?_⟩
  · rw [sliceQ,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans
      (((h i).1 _).trans (le_add_of_nonneg_right hA))
  · intro u
    have hd : |m - m' u| ≤ dist v u := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [← Real.dist_eq]
      refine (dist_le_pi_dist _ _ i).trans ?_
      rw [Prod.dist_eq,show dist v.2 u.2 = max (dist v.2.1 u.2.1) (dist v.2.2 u.2.2)
        from Prod.dist_eq]
      exact (le_max_left _ _).trans (le_max_right _ _)
    have hf : |f v - f u| ≤ A * dist v u := by
      refine ((h i).2 _ _).trans (mul_le_mul_of_nonneg_left ?_ hA)
      rw [sub_sub_sub_cancel_left,abs_sub_comm]
      exact centreAt_dist Y v u i
    change |m * f v - m' u * f u| ≤ _
    rw [show m * f v - m' u * f u = m * (f v - f u) + f u * (m - m' u) by ring,add_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hm).trans hf)
      (mul_le_mul ((h i).1 _) hd (abs_nonneg _) hA)

end Glass.LeafTable
