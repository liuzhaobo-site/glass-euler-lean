import Paper.Sections.PrincipalSpatial
import Paper.Sections.SpatialComparison

/-! §9.3. Bounds on a frozen orbit parametrized by cumulative group mass. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {a b γ ε p v S m K B : ℝ} {Q : ℝ → ℝ}

theorem principal_curve_spatial_deriv (γ ε p v S m a : ℝ) (hQ : Continuous Q) (x : ℝ) :
    let W := fun y => principalCurve γ ε p v S m (∫ z in a..y, Q z)
    HasDerivAt W (W x * (Q x • shockField γ ε m)) x := by
  intro W
  have hd : HasDerivAt (fun y => ∫ z in a..y, Q z) (Q x) x :=
    intervalIntegral.integral_hasDerivAt_right (hQ.intervalIntegrable a x)
      hQ.stronglyMeasurable.stronglyMeasurableAtFilter hQ.continuousAt
  rw [mul_smul_comm]
  exact (principalCurve_deriv γ ε p v S m _).scomp x hd

theorem principal_norm_integral (hQ : Continuous Q) (hn : ∀ y ∈ Icc a b, 0 ≤ Q y)
    (hm : (∫ y in a..b, Q y) = m) {R₀ : GasMatrix} (hR : ‖R₀‖ ≤ K)
    {x : ℝ} (hx : x ∈ Icc a b) :
    (∫ y in a..x, ‖Q y • R₀‖) ≤ K*m := by
  have ha : a ≤ b := hx.1.trans hx.2
  have hm' : 0 ≤ m := hm ▸ intervalIntegral.integral_nonneg ha hn
  have hc : Continuous (fun y => ‖Q y • R₀‖) := (hQ.smul continuous_const).norm
  calc
    _ ≤ ∫ y in a..b, ‖Q y • R₀‖ :=
      intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Eventually.of_forall fun _ => norm_nonneg _) (hc.intervalIntegrable a b)
    _ ≤ ∫ y in a..b, K*Q y := by
      apply intervalIntegral.integral_mono_on ha (hc.intervalIntegrable a b)
        ((continuous_const.mul hQ).intervalIntegrable a b)
      intro y hy
      rw [norm_smul,Real.norm_of_nonneg (hn y hy),mul_comm]
      exact mul_le_mul_of_nonneg_right hR (hn y hy)
    _ = _ := by rw [intervalIntegral.integral_const_mul,hm]

theorem principal_curve_bound (hQ : Continuous Q) (hn : ∀ y ∈ Icc a b, 0 ≤ Q y)
    (hm : (∫ y in a..b, Q y) = m) (hR : ‖shockField γ ε m‖ ≤ K)
    (hB : ‖gasMatrix γ p v S‖ ≤ B) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖principalCurve γ ε p v S m (∫ z in a..x, Q z) - gasMatrix γ p v S‖ ≤
      B * exp (K*m) * (K*m) := by
  let Z₀ := gasMatrix γ p v S
  let W := fun y => principalCurve γ ε p v S m (∫ z in a..y, Q z)
  let A := fun y => Q y • shockField γ ε m
  have hw : ∀ y, HasDerivAt W (W y * A y) y :=
    principal_curve_spatial_deriv γ ε p v S m a hQ
  have hx₀ : W a = Z₀ := by simp [W,Z₀,principalCurve]
  have hd (y : ℝ) : HasDerivAt (fun _ => Z₀) (Z₀ * 0) y := by
    rw [mul_zero]
    exact hasDerivAt_const _ _
  have he := spatial_comparison (Z := W) (W := fun _ => Z₀) (R := A)
    (A := fun _ => 0) hx.1 (hQ.smul continuous_const) continuous_const hw hd hx₀ (fun _ _ => hB)
  simp only [sub_zero] at he
  have hI := principal_norm_integral hQ hn hm hR hx
  have hB' := (norm_nonneg _).trans hB
  exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hI) hB') hI
    (intervalIntegral.integral_nonneg hx.1 fun _ _ => norm_nonneg _) (by positivity))

theorem principal_curve_near {P : GasMatrix} {r : ℝ} (hQ : Continuous Q)
    (hn : ∀ y ∈ Icc a b, 0 ≤ Q y) (hm : (∫ y in a..b, Q y) = m)
    (hR : ‖shockField γ ε m‖ ≤ K) (hB : ‖gasMatrix γ p v S‖ ≤ B)
    (hP : ‖gasMatrix γ p v S-P‖ ≤ r/2)
    (hs : K*m ≤ 1) (ht : B * exp 1 * (K*m) ≤ r/2) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖principalCurve γ ε p v S m (∫ z in a..x, Q z) - P‖ ≤ r := by
  have hK := (norm_nonneg _).trans hR
  have hB' := (norm_nonneg _).trans hB
  have hm' : 0 ≤ m := hm ▸ intervalIntegral.integral_nonneg (hx.1.trans hx.2) hn
  have hu := (principal_curve_bound hQ hn hm hR hB hx).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hs) hB')
      (mul_nonneg hK hm')).trans ht)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (gasMatrix γ p v S) _).trans
    ((add_le_add hu hP).trans_eq (by ring))

end Glass
