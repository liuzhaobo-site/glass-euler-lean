import Next.ChartInvariant

namespace Glass.Tilt

/-- A compact set of physical chart values gives one derivative bound
for both invariants and all input maps with the prescribed derivative bound. -/
theorem chart_bound {γ J : ℝ} {B : Set State} {g : State → State}
    (hg : 1 < γ) (hB : IsCompact B)
    (hr : ∀ y ∈ B, Physical γ (g y) ∧ ContDiffAt ℝ 1 g y) (hJ : 0 < J) :
    ∃ M : ℝ, 0 < M ∧ ∀ (Y : Plane → State) (p : Plane), ContDiffAt ℝ 1 Y p →
      Y p ∈ B → ‖fderiv ℝ Y p‖ ≤ J → ∀ i, ContDiffAt ℝ 1 (chartInv γ g i ∘ Y) p ∧
        ‖fderiv ℝ (chartInv γ g i ∘ Y) p‖ ≤ M := by
  have hc (i : Bool) : ContinuousOn (fderiv ℝ (chartInv γ g i)) B := by
    intro y hy
    exact ((chartInv_reg hg (hr y hy).1 (hr y hy).2 i).continuousAt_fderiv
      one_ne_zero).continuousWithinAt
  obtain ⟨A,hA⟩ := hB.exists_bound_of_continuousOn (hc false)
  obtain ⟨D,hD⟩ := hB.exists_bound_of_continuousOn (hc true)
  let K := max 1 (max A D)
  have hK : 0 < K := one_pos.trans_le (le_max_left _ _)
  refine ⟨K * J,mul_pos hK hJ,?_⟩
  intro Y p hY hp hd i
  have hi := chartInv_reg hg (hr _ hp).1 (hr _ hp).2 i
  refine ⟨hi.comp p hY,?_⟩
  rw [fderiv_comp _ hi.differentiableAt_one hY.differentiableAt_one]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ?_ hd (norm_nonneg _) hK.le)
  apply le_trans _ (le_max_right 1 (max A D))
  cases i
  · exact (hA _ hp).trans (le_max_left _ _)
  · exact (hD _ hp).trans (le_max_right _ _)

end Glass.Tilt
