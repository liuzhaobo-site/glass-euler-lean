import Paper.Sections.PrincipalCurveBound

open MeasureTheory Set NormedSpace
open scoped Matrix.Norms.Operator
namespace Glass.New12
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

/-- Equation (9.10), retaining the order of all matrix products. -/
theorem frozen_endpoint {a b m : ℝ} {Z R : ℝ → GasMatrix} {Q : ℝ → ℝ}
    (D : GasMatrix) (hab : a ≤ b) (hQ : Continuous Q)
    (hm : (∫ y in a..b, Q y) = m) (hc : ContinuousOn R (Icc a b))
    (hz : ∀ y ∈ Icc a b, HasDerivAt Z (Z y * R y) y) :
    Z b - Z a * exp (m • D) =
      ∫ y in a..b, Z y * (R y - Q y • D) * exp ((m - ∫ t in a..y, Q t) • D) := by
  let W := fun y => exp ((m - ∫ t in a..y, Q t) • D)
  have hw (x : ℝ) : HasDerivAt W ((-Q x) • (D * W x)) x := by
    have hd : HasDerivAt (fun y => ∫ t in a..y, Q t) (Q x) x :=
      intervalIntegral.integral_hasDerivAt_right (hQ.intervalIntegrable a x)
        hQ.stronglyMeasurable.stronglyMeasurableAtFilter hQ.continuousAt
    exact (hasDerivAt_exp_smul_const' D _).scomp x (hd.const_sub m)
  have hW : Continuous W := continuous_iff_continuousAt.mpr fun x => (hw x).continuousAt
  have hZ : ContinuousOn Z (Icc a b) := fun x hx => (hz x hx).continuousAt.continuousWithinAt
  have hD (x) (hx : x ∈ Icc a b) : HasDerivAt (fun y => Z y * W y)
      (Z x * (R x - Q x • D) * W x) x := by
    convert (hz x hx).mul (hw x) using 1
    rw [mul_sub,sub_mul,neg_smul,mul_neg,sub_eq_add_neg,mul_smul_comm,
      smul_mul_assoc,mul_assoc,mul_smul_comm,mul_assoc]
  have hi : IntervalIntegrable (fun x => Z x * (R x - Q x • D) * W x) volume a b := ((hZ.mul (hc.sub (hQ.smul (continuous_const (y := D))).continuousOn)).mul
    hW.continuousOn).intervalIntegrable_of_Icc hab
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => hD y (by rwa [uIcc_of_le hab] at hy)) hi
  simpa [W,hm] using h.symm

end Glass.New12

