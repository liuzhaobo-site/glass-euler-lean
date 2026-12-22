import Next.RowRange
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! §§7.2, 8.4. Uniform bounds for the inverse along reconstructed profiles.
Use the zero-mass slice to control the projected mean on the entire closed
ball. The spatial estimate then requires only the integral of the generator. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem inverse_change {M : ℝ} {A B : GasMatrix} (ha : IsUnit A) (hb : IsUnit B)
    (hi : ‖A⁻¹‖ ≤ M) (hj : ‖B⁻¹‖ ≤ M) :
    ‖A⁻¹ - B⁻¹‖ ≤ M^2 * ‖A-B‖ := by
  have hm := (norm_nonneg _).trans hi
  have he : A⁻¹ - B⁻¹ = A⁻¹ * (B-A) * B⁻¹ := by
    rw [mul_sub,sub_mul,mul_assoc A⁻¹ B,Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hb), Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp ha),mul_one,one_mul]
  rw [he, norm_sub_rev A, sq, mul_right_comm M M]
  exact (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _)))
    hj (norm_nonneg _) (by positivity))

private theorem from_point {Z R : ℝ → GasMatrix}
    (hz : ∀ x, HasDerivAt Z (Z x * R x) x)
    (hr : Continuous R) (hi : Integrable R) (hs : (∫ t, ‖R t‖) ≤ 1/2)
    (x y : ℝ) : ‖Z y‖ ≤ 2 * ‖Z x‖ := by
  have hc : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  obtain ⟨p,hp,hmax⟩ := (isCompact_uIcc (a := x) (b := y)).exists_isMaxOn
    ⟨x,left_mem_uIcc⟩ hc.norm.continuousOn
  have hsub := uIoc_subset_uIcc.trans (uIcc_subset_Icc (show x ∈ uIcc x y from left_mem_uIcc) hp)
  have hd : ‖Z p - Z x‖ ≤ ‖Z p‖ * (1/2) := by
    have hint : IntervalIntegrable (fun t => Z t * R t) volume x p :=
      (hc.mul hr).intervalIntegrable x p
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hz t) hint]
    apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    calc
      _ ≤ ∫ t in uIoc x p, ‖Z p‖ * ‖R t‖ := by
        apply integral_mono_ae hint.norm.def' (hi.norm.integrableOn.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hmax (hsub ht)) (norm_nonneg _))
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral hi.norm
          (Eventually.of_forall fun _ => norm_nonneg _)).trans hs) (norm_nonneg _)
  exact (show ‖Z y‖ ≤ ‖Z p‖ from hmax right_mem_uIcc).trans
    (by linarith only [hd,norm_sub_norm_le (Z p) (Z x)])

private theorem inverse_from_mean {Z R : ℝ → GasMatrix} {A : GasMatrix}
    (hz : SpatialSlice R A Z) (hr : Continuous R) (hi : Integrable R)
    (hs : (∫ t, ‖R t‖) ≤ 1/2) (ha : IsUnit A) (x : ℝ) (hu : IsUnit (Z x)) :
    ‖(Z x)⁻¹‖ ≤ 2 * ‖(1 : GasMatrix)‖ * ‖A⁻¹‖ := by
  let W := fun t => (Z x)⁻¹ * Z t
  have hd (t) : HasDerivAt W (W t * R t) t := by
    unfold W
    rw [mul_assoc]
    exact (hz.1 t).const_mul _
  have hW (t) : ‖W t‖ ≤ 2 * ‖(1 : GasMatrix)‖ := by
    have hx : W x = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
    simpa only [hx] using from_point hd hr hi hs x t
  have hc : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hz.1 t).continuousAt
  have hI : IntegrableOn Z (Ioo (0:ℝ) 1) := hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have he : (∫ t in Ioo (0:ℝ) 1, W t) = (Z x)⁻¹ * A := by
    rw [← hz.2]
    exact (ContinuousLinearMap.mul ℝ GasMatrix (Z x)⁻¹).integral_comp_comm hI
  have hb : ‖(Z x)⁻¹ * A‖ ≤ 2 * ‖(1 : GasMatrix)‖ := by
    rw [← he]
    refine (norm_integral_le_of_norm_le (integrable_const (2 * ‖(1 : GasMatrix)‖))
      (ae_of_all _ hW)).trans_eq ?_
    rw [setIntegral_const,show volume.real (Ioo (0:ℝ) 1) = 1 by simp [Measure.real],one_smul]
  calc
    _ = ‖(Z x)⁻¹ * A * A⁻¹‖ := by
      rw [mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha),mul_one]
    _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

variable {γ r δ C : ℝ} {p : Glass.State}

theorem SliceRange.mean_unit (h : SliceRange γ p r δ C) (A : GasMatrix)
    (ha : A ∈ closedBall (stateMatrix γ p) r) : IsUnit (toTri A) := by
  obtain ⟨φ,hφ⟩ := exists_leaf_kernel
  let v : SliceState 0 Unit Unit := (0,0,A)
  have hv : positiveTotal v.2.1 ≤ 0 := by simp [positiveTotal,v]
  have hu := (h.estimates smoothTransition_cut hφ zero_lt_one 0 0 ∅ 0 v 0 hv h.mass.le ha).2.2.2
  have he := hu.bound 0
  rw [mul_zero] at he
  replace he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
  change IsUnit (toTri v.2.2)
  rw [← he]
  exact gasMatrix_isUnit _ _ _ _

theorem SliceRange.inverse_bound (h : SliceRange γ p r δ C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
      {H₀ φ : ℝ → ℝ} {w : ℝ}, IsCutProfile H₀ → IsLeafKernel φ → 0 < w →
      ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ) (v : SliceState L κ ν),
        positiveTotal v.2.1 ≤ δ → v.2.2 ∈ closedBall (stateMatrix γ p) r →
        ∀ x, let A := stateMatrix γ (sliceProfile γ H₀ φ w Z Y S t v x)
             IsUnit A ∧ ‖A‖ ≤ M ∧ ‖A⁻¹‖ ≤ M := by
  have hc : ContinuousOn (fun A => (toTri A)⁻¹) (closedBall (stateMatrix γ p) r) := by
    intro A ha
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact ((differentiableAt_inverse (𝕜 := ℝ) (h.mean_unit A ha)).continuousAt.comp
      continuous_toTri.continuousAt).continuousWithinAt
  obtain ⟨D,hD⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  refine ⟨max 1 (max (C * δ + r + ‖stateMatrix γ p‖) (2 * ‖(1 : GasMatrix)‖ * D)),
    le_max_left _ _,?_⟩
  intro L κ ν _ _ H₀ φ w hc₀ hφ hw Z Y S t v hv hm x A
  obtain ⟨hr,hi,hs,hu⟩ := h.estimates hc₀ hφ hw Z Y S t v δ hv le_rfl hm
  have ha : IsUnit A := gasMatrix_isUnit _ _ _ _
  refine ⟨ha,le_max_of_le_right (le_max_of_le_left ?_),
    le_max_of_le_right (le_max_of_le_right ?_)⟩
  · exact (norm_le_norm_sub_add A (stateMatrix γ p)).trans
      (add_le_add (h.matrix_near hc₀ hφ hw Z Y S t v hv le_rfl hm x) le_rfl)
  · exact (inverse_from_mean hu.slice hr hi hs (h.mean_unit _ hm) x ha).trans
      (mul_le_mul_of_nonneg_left (hD _ hm) (by positivity))

end Glass.LeafTable
