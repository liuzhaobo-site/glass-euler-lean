import Endpoint12
import Paper.Sections.FrozenLip

open Set MeasureTheory
open scoped Matrix.Norms.Operator ContDiff
namespace Glass.New12
attribute [local instance] gasMatrixOpTopology
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
noncomputable def movingFlux (γ c : ℝ) (M : GasMatrix) :=
  flux γ (stateMatrixInverse γ M) + c • stateMatrixInverse γ M

variable {a b γ c : ℝ} {Z R : ℝ → GasMatrix}

/-- Exact signed transverse correction to the moving flux on a single envelope. -/
theorem envelope_flux (hg : 1 < γ) (hab : a ≤ b)
    (hc : ContinuousOn R (Icc a b)) (hz : ∀ y ∈ Icc a b, HasDerivAt Z (Z y * R y) y)
    (hp : ∀ y ∈ Icc a b, Z y 0 0 ≠ 0 ∧ Z y 2 2 ≠ 0)
    (T : ℝ → GasMatrix) (ht : ContinuousOn T (Icc a b)) :
    (∫ y in a..b, frozenTerm γ (Z y) (R y - T y) c) =
    movingFlux γ c (Z b) - movingFlux γ c (Z a) -
      ∫ y in a..b, frozenTerm γ (Z y) (T y) c := by
  have hZ : ContinuousOn Z (Icc a b) := fun x hx => (hz x hx).continuousAt.continuousWithinAt
  have hi (F : ℝ → GasMatrix) (hf : ContinuousOn F (Icc a b)) :
      IntervalIntegrable (fun y => frozenTerm γ (Z y) (F y) c) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro y hy
    have hw : ContinuousWithinAt (fun x => (Z x,F x,c)) (Icc a b) y := (hZ y hy).prodMk_nhds ((hf y hy).prodMk_nhds continuousWithinAt_const)
    have hcont := (frozenTerm_smooth (x := (Z y,F y,c)) hg (hp y hy).1 (hp y hy).2).continuousAt
    exact hcont.comp_continuousWithinAt (f := fun x => (Z x,F x,c)) hw
  have hd (y) (hy : y ∈ Icc a b) : HasDerivAt (fun x => movingFlux γ c (Z x))
      (frozenTerm γ (Z y) (R y) c) y := by
    have hu := (stateMatrixInverse_smooth γ (hp y hy).1 (hp y hy).2).differentiableAt
      (by simp)
    have hw : Physical γ (stateMatrixInverse γ (Z y)) := gasState_physical hg _ _ _
    have hf := ((flux_smooth γ).contDiffAt ((physical_open hg).mem_nhds hw)).differentiableAt
      (by simp)
    have h : DifferentiableAt ℝ (movingFlux γ c) (Z y) :=
      (hf.comp (Z y) hu).add (hu.const_smul c)
    exact h.hasFDerivAt.comp_hasDerivAt y (hz y hy)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => hd y (by rwa [uIcc_of_le hab] at hy)) (hi R hc)
  rw [← h,← intervalIntegral.integral_sub (hi R hc) (hi T ht)]
  simp only [frozenTerm,mul_sub,map_sub]

end Glass.New12



