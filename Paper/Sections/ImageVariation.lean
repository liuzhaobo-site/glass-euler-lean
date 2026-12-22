import Paper.Sections.ReconstructionBound
import Paper.Sections.SliceLimit

/-! A Lipschitz change of coordinates after an integrable matrix ODE.
We require the distance comparison only on the image. -/
open Set MeasureTheory
open scoped Matrix.Norms.Operator ENNReal
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem image_variation {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup E] {Z D : ℝ → F} {U : ℝ → E} {K : ℝ}
    (hk : 0 ≤ K) (hd : ∀ x, HasDerivAt Z (D x) x) (hi : Integrable D)
    (hl : ∀ x y, ‖U x-U y‖ ≤ K*‖Z x-Z y‖) :
    eVariationOn U univ ≤ ENNReal.ofReal (K * ∫ x, ‖D x‖) := by
  apply iSup_le
  rintro ⟨n,u,hu,_⟩
  simp only [edist_dist,dist_eq_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i ∈ Finset.range n, K*(∫ x in u i..u (i+1), ‖D x‖) := by
      apply Finset.sum_le_sum
      intro i _
      refine (hl _ _).trans (mul_le_mul_of_nonneg_left ?_ hk)
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hd x) hi.intervalIntegrable]
      apply intervalIntegral.norm_integral_le_integral_norm (hu (Nat.le_succ i))
    _ ≤ _ := by
      rw [← Finset.mul_sum,intervalIntegral.sum_integral_adjacent_intervals
        (fun _ _ => hi.norm.intervalIntegrable),intervalIntegral.integral_of_le (hu (Nat.zero_le n))]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hi.norm (ae_of_all _ (fun _ => norm_nonneg _))) hk

theorem matrix_variation {Z R : ℝ → GasMatrix} {U : Profile} {K B D : ℝ}
    (hk : 0 ≤ K) (hb : 0 ≤ B) (hz : ∀ x, ‖Z x‖ ≤ B)
    (hd : ∀ x, HasDerivAt Z (Z x * R x) x) (hi : Integrable R)
    (hr : (∫ x, ‖R x‖) ≤ D) (hl : ∀ x y, ‖U x-U y‖ ≤ K*‖Z x-Z y‖) :
    eVariationOn U univ ≤ ENNReal.ofReal (K*(B*D)) := by
  let F := fun x => Z x * R x
  have hc : Continuous Z := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hm (x) : ‖F x‖ ≤ B * ‖R x‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hz x) (norm_nonneg _))
  have hi' : Integrable F := (hi.norm.const_mul B).mono'
    (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable) (ae_of_all _ hm)
  refine (image_variation hk hd hi' hl).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left ?_ hk))
  refine (integral_mono hi'.norm (hi.norm.const_mul B) hm).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hr hb

end Glass
