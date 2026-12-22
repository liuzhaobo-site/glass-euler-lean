import Paper.Sections.AnchorTransport
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! §9.3. A localized cancellation has a primitive supported in the same
interval. Sources outside the material interval give constant primitives
there, even if their total integral does not vanish. -/
open MeasureTheory Set Filter
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {f : ℝ → GasMatrix} {a b x y : ℝ}

theorem local_primitive_support (hz : (∫ y, f y) = 0)
    (hs : ∀ᵐ y, y ∉ Icc a b → f y = 0) :
    Function.support (fun x => ∫ y in Iic x, f y) ⊆ Icc a b := by
  intro x hx
  change (∫ y in Iic x, f y) ≠ 0 at hx
  constructor
  · by_contra! h
    apply hx
    apply setIntegral_eq_zero_of_ae_eq_zero
    filter_upwards [hs] with y hy
    exact fun hxy => hy (fun hmem => h.not_ge (hmem.1.trans hxy))
  · by_contra! h
    apply hx
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).trans hz
    filter_upwards [hs] with y hy
    exact fun hxy => hy (fun hmem => hxy (hmem.2.trans h.le))

theorem local_primitive_global (hf : Integrable f) (hz : (∫ y, f y) = 0)
    (hs : ∀ᵐ y, y ∉ Icc a b → f y = 0) :
    Integrable (fun x => ∫ y in Iic x, f y) ∧
    (∫ x, ‖∫ y in Iic x, f y‖) ≤ (b-a) * ∫ y, ‖f y‖ := by
  let P := fun x => ∫ y in Iic x, f y
  have hp : Function.support P ⊆ Icc a b := local_primitive_support hz hs
  have hc : ContinuousOn P (Icc a b) :=
    (hf.integrableOn (s := Iic b)).continuousOn_Iic_primitive_Iic.mono Icc_subset_Iic_self
  have hi : IntegrableOn P (Icc a b) := hc.integrableOn_Icc
  refine ⟨(integrableOn_iff_integrable_of_support_subset hp).mp hi,?_⟩
  have he : (∫ x in Icc a b, ‖P x‖) = ∫ x, ‖P x‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      by rw [show P x = 0 from by_contra fun h => hx (hp h),norm_zero]
  rw [← he]
  rcases le_or_gt a b with hab|hab
  · calc
      _ ≤ ∫ _ in Icc a b, (∫ y, ‖f y‖) := by
        apply integral_mono hi.norm (integrableOn_const (by simp))
        intro x
        exact (norm_integral_le_integral_norm _).trans
          (setIntegral_le_integral hf.norm (ae_of_all _ fun _ => norm_nonneg _))
      _ = _ := by rw [setIntegral_const,Real.volume_real_Icc_of_le hab,smul_eq_mul]
  · have h₀ : (∫ y, ‖f y‖) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hs] with y hy
      simp [hy (by simp [Icc_eq_empty_of_lt hab])]
    simp [h₀,Icc_eq_empty_of_lt hab]

theorem local_primitive (hf : Integrable f) (hz : (∫ y, f y) = 0)
    (hs : ∀ᵐ y, y ∉ Icc a b → f y = 0) :
    Integrable (fun x => ∫ y in Iic x, f y) ∧
    (∫ x in Ioo (0:ℝ) 1, ‖∫ y in Iic x, f y‖) ≤ (b-a) * ∫ y, ‖f y‖ := by
  obtain ⟨hi,hu⟩ := local_primitive_global hf hz hs
  exact ⟨hi,(setIntegral_le_integral hi.norm (ae_of_all _ fun _ => norm_nonneg _)).trans hu⟩

theorem local_primitive_const (hf : Integrable f)
    (hs : ∀ᵐ z, z ∈ Ioo (0:ℝ) 1 → f z = 0)
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    (∫ z in Iic x, f z) = ∫ z in Iic y, f z := by
  wlog h : y ≤ x generalizing x y
  · exact (this hy hx (le_of_not_ge h)).symm
  rw [← sub_eq_zero,intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
    intervalIntegral.integral_of_le h]
  apply setIntegral_eq_zero_of_ae_eq_zero
  filter_upwards [hs] with z hz
  exact fun hz' => hz ⟨hy.1.trans hz'.1,hz'.2.trans_lt hx.2⟩

theorem local_primitive_outside (hf : Integrable f)
    (hs : ∀ᵐ z, z ∉ Icc a b → f z = 0) (hout : b ≤ 0 ∨ 1 ≤ a)
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    (∫ z in Iic x, f z) = ∫ z in Iic y, f z := by
  refine local_primitive_const hf ?_ hx hy
  filter_upwards [hs] with z hz
  intro hu
  apply hz
  intro hm
  exact hout.elim (fun h => hu.1.not_ge (hm.2.trans h)) (fun h => hu.2.not_ge (h.trans hm.1))

end Glass
