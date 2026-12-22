import Paper.Sections.PrincipalFlux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! §9.3. Spatial cancellation follows by substitution of the cumulative density,
without strict monotonicity of the mass coordinate or positivity on the support. -/
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.Operator ContDiff
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem cumulative_substitution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {q : ℝ → ℝ} (hq : Continuous q) {g : ℝ → E} (hg : Continuous g)
    (a b : ℝ) :
    (∫ x in a..b, q x • g (∫ y in a..x, q y)) =
      ∫ r in (0:ℝ)..(∫ y in a..b, q y), g r := by
  have hd (x : ℝ) : HasDerivAt (fun t => ∫ y in a..t, q y) (q x) x :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable a x)
      hq.stronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  simpa only [Function.comp_apply,intervalIntegral.integral_same] using
    intervalIntegral.integral_deriv_smul_comp (a := a) (b := b)
      (fun x _ => hd x) hq.continuousOn hg

variable {γ ε : ℝ}

theorem principal_integrand_continuous (hg : 1 < γ) (ε p v S m c : ℝ) :
    let Z := principalCurve γ ε p v S m
    Continuous (fun r => fderiv ℝ (fun M => flux γ (stateMatrixInverse γ M) +
      c • stateMatrixInverse γ M) (Z r) (Z r * shockField γ ε m)) := by
  intro Z
  refine continuous_iff_continuousAt.mpr fun r => ?_
  have hp := principalCurve_pos γ ε p v S m r
  have hu : ContDiffAt ℝ 1 (stateMatrixInverse γ) (Z r) :=
    (stateMatrixInverse_smooth γ hp.1.ne' hp.2.ne').of_le (by simp)
  have hw : Physical γ (stateMatrixInverse γ (Z r)) := gasState_physical hg _ _ _
  have hf : ContDiffAt ℝ 1 (flux γ) (stateMatrixInverse γ (Z r)) :=
    ((flux_smooth γ).contDiffAt ((physical_open hg).mem_nhds hw)).of_le (by simp)
  have hG : ContDiffAt ℝ 1 (fun M => flux γ (stateMatrixInverse γ M) +
      c • stateMatrixInverse γ M) (Z r) :=
    (hf.comp (Z r) hu).add ((contDiffAt_const (c := c)).smul hu)
  have hz : ContinuousAt Z r := (principalCurve_deriv γ ε p v S m r).continuousAt
  exact ((hG.continuousAt_fderiv one_ne_zero).comp hz).clm_apply (hz.mul continuousAt_const)

theorem principal_spatial_zero (hg : 1 < γ) (he : ε = -1 ∨ ε = 1) (p v S : ℝ)
    {q : ℝ → ℝ} (hq : Continuous q) {a b m : ℝ} (hm : (∫ y in a..b, q y) = m) :
    let Z := fun x => principalCurve γ ε p v S m (∫ y in a..x, q y)
    let c := -ε * acousticC γ p S * chi γ (-ε*m)
    (∫ x in a..b, q x • fderiv ℝ (fun M => flux γ (stateMatrixInverse γ M) +
      c • stateMatrixInverse γ M) (Z x) (Z x * shockField γ ε m)) = 0 := by
  intro Z c
  have h := cumulative_substitution hq (principal_integrand_continuous hg ε p v S m c) a b
  rw [hm] at h
  exact h.trans (principal_flux_zero hg he p v S m)

end Glass
