import Paper.Sections.Relative
import Paper.Sections.Compatibility
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Uniqueness of the spatial reconstruction in §7, eq:space. The right logarithmic
derivative determines a matrix path up to a constant left multiplier. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass

set_option backward.isDefEq.respectTransparency false

/-- No regularity of R itself, nor invertibility of W, is required. -/
theorem relative_constant (Z W : ℝ → GasMatrix) {R : ℝ → GasMatrix}
    (hu : ∀ x, IsUnit (Z x))
    (hz : ∀ x, HasDerivAt Z (Z x * R x) x)
    (hw : ∀ x, HasDerivAt W (W x * R x) x) (x : ℝ) :
    W x * (Z x)⁻¹ = W 0 * (Z 0)⁻¹ := by
  let Y := fun t => W t * (Z t)⁻¹
  have hi (t : ℝ) : DifferentiableAt ℝ (fun r => (Z r)⁻¹) t := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (differentiableAt_inverse (𝕜 := ℝ) (hu t)).comp t (hz t).differentiableAt
  have hd : Differentiable ℝ Y :=
    fun t => (hw t).differentiableAt.mul (hi t)
  have he (t : ℝ) : Y t * Z t = W t := by
    rw [show Y t = W t * (Z t)⁻¹ from rfl, mul_assoc,Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hu t)),mul_one]
  have hprod : Y * Z = W := funext he
  have hzero (t : ℝ) : deriv Y t = 0 := by
    have h := (hd t).hasDerivAt.mul (hz t)
    rw [hprod] at h
    have h' := h.unique (hw t)
    rw [← mul_assoc (Y t),he,add_eq_right] at h'
    have hh := congrArg (fun A : GasMatrix => A * (Z t)⁻¹) h'
    simpa only [Matrix.mul_nonsing_inv_cancel_right _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hu t)),zero_mul] using hh
  exact is_const_of_deriv_eq_zero hd hzero x 0

attribute [local instance] Glass.gasMatrixOpTopology

/-- Equal invertible unit-interval means fix the remaining constant. -/
theorem reconstruction_unique (Z W : ℝ → GasMatrix) {R : ℝ → GasMatrix}
    (hu : ∀ x, IsUnit (Z x))
    (hz : ∀ x, HasDerivAt Z (Z x * R x) x)
    (hw : ∀ x, HasDerivAt W (W x * R x) x)
    (heq : (∫ x in Ioo (0:ℝ) 1, W x) = ∫ x in Ioo (0:ℝ) 1, Z x)
    (hm : IsUnit (∫ x in Ioo (0:ℝ) 1, Z x)) : W = Z := by
  let C := W 0 * (Z 0)⁻¹
  have h (x : ℝ) : W x = C * Z x := by
    unfold C
    rw [← relative_constant Z W hu hz hw x, mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hu x)),mul_one]
  have hc : Continuous Z := continuous_iff_continuousAt.mpr fun x => (hz x).continuousAt
  have hi : IntegrableOn Z (Ioo 0 1) := hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi' : (∫ x in Ioo (0:ℝ) 1, W x) = C * ∫ x in Ioo (0:ℝ) 1, Z x := by
    simp_rw [h]
    exact (ContinuousLinearMap.mul ℝ GasMatrix C).integral_comp_comm hi
  have hC : C = 1 := by
    let A := ∫ x in Ioo (0:ℝ) 1, Z x
    have hw' : C * A = A := hi'.symm.trans heq
    have ha := (Matrix.isUnit_iff_isUnit_det A).mp hm
    calc
      _ = C * A * A⁻¹ := (Matrix.mul_nonsing_inv_cancel_right A C ha).symm
      _ = 1 := by rw [hw',Matrix.mul_nonsing_inv _ ha]
  exact funext fun x => (h x).trans (by rw [hC,one_mul])

/-- Positive diagonal entries suffice for invertibility, regardless of shear. -/
theorem triGroup_isUnit {a u b : ℝ} (ha : 0 < a) (hb : 0 < b) : IsUnit (triGroup a u b) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <|
    Matrix.isUnit_det_of_right_inverse (triGroup_rightInverse ha.ne' hb.ne')

/-- A triangular path with positive diagonal entries solves the prescribed-mean
problem uniquely even among matrix paths of unrestricted shape. -/
theorem reconstruct_unique {h v w : ℝ → ℝ} {a u b : ℝ} {R W : ℝ → GasMatrix}
    (ha : 0 < a) (hb : 0 < b)
    (hp : ∀ x, 0 < h x ∧ 0 < w x)
    (hd : ∀ x, HasDerivAt (fun y => triGroup (h y) (v y) (w y))
      (triGroup (h x) (v x) (w x) * R x) x)
    (hm : (∫ x in Ioo (0:ℝ) 1, triGroup (h x) (v x) (w x)) = triGroup a u b)
    (hw : ∀ x, HasDerivAt W (W x * R x) x)
    (hmw : (∫ x in Ioo (0:ℝ) 1, W x) = triGroup a u b) :
    W = fun x => triGroup (h x) (v x) (w x) := by
  refine reconstruction_unique _ W (fun x => triGroup_isUnit (hp x).1 (hp x).2)
    hd hw (hmw.trans hm.symm) ?_
  rw [hm]
  exact triGroup_isUnit ha hb

end Glass
