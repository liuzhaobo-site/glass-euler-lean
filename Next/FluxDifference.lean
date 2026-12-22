import Paper.Sections.MeanDrift

/-! §7.2. Perturb the two factors in the spatial mean separately.
The order of matrix multiplication is essential. -/
open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem mean_flux_difference {U V F G : ℝ → GasMatrix} {A B D K d : ℝ}
    (hU : Continuous U) (hV : Continuous V) (hF : Continuous F) (hG : Continuous G)
    (hi : Integrable F) (hj : Integrable G) (hK : 0 ≤ K) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hv : ∀ x, ‖V x‖ ≤ B) (hu : ∀ x, ‖U x - V x‖ ≤ K * d)
    (hf : (∫ x, ‖F x‖) ≤ A) (hg : (∫ x, ‖F x - G x‖) ≤ D * d) :
    ‖-(∫ x in (0:ℝ)..1, U x * F x) - -(∫ x in (0:ℝ)..1, V x * G x)‖ ≤
      (K * A + B * D) * d := by
  have h₁ := mean_flux_bound (mul_nonneg hK hd) (hU.sub hV) hF hu hi
    (show (∫ x, ‖F x‖) ≤ A * 1 by rwa [mul_one])
  have h₂ := mean_flux_bound hB hV (hF.sub hG) hv (hi.sub hj) hg
  have he : (∫ x in (0:ℝ)..1, U x * F x) - (∫ x in (0:ℝ)..1, V x * G x) =
      (∫ x in (0:ℝ)..1, (U x - V x) * F x) + (∫ x in (0:ℝ)..1, V x * (F x - G x)) := by
    rw [← intervalIntegral.integral_sub (f := fun x => U x * F x) (g := fun x => V x * G x)
      ((hU.mul hF).intervalIntegrable _ _)
      ((hV.mul hG).intervalIntegrable _ _),
      ← intervalIntegral.integral_add (f := fun x => (U x - V x) * F x)
        (g := fun x => V x * (F x - G x)) (((hU.sub hV).mul hF).intervalIntegrable _ _)
        ((hV.mul (hF.sub hG)).intervalIntegrable _ _)]
    simp only [sub_mul, mul_sub, sub_add_sub_cancel]
  rw [neg_sub_neg, norm_sub_rev, he]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Glass.LeafTable
