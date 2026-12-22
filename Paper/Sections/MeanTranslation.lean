import Paper.Sections.Variation
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Right spatial averages on the interior strip. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Glass

variable {L h ρ : ℝ} {f : Profile}

def rightMean (h : ℝ) (f : Profile) (x : ℝ) : State :=
  h⁻¹ • ∫ y in Ioo (0 : ℝ) h, f (x+y)

/-- Shearing the averaging rectangle uses only values strictly inside the strip. -/
theorem rightMean_integrable_prod (h : ℝ) (hf : Integrable f (dx L)) :
    Integrable (fun z : ℝ × ℝ => f (z.1+z.2)) ((dx (L-h)).prod (dx h)) := by
  have : IsFiniteMeasure (dx h) := by unfold dx; infer_instance
  have hi := hf.comp_fst (dx h)
  unfold dx at hi ⊢
  rw [Measure.prod_restrict] at hi ⊢
  have hp := (measurePreserving_add_prod (volume : Measure ℝ) volume).restrict_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo : MeasurableSet (Ioo 0 L ×ˢ Ioo 0 h))
  refine IntegrableOn.mono_set (hp.integrable_comp_of_integrable hi) ?_
  rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩,hy⟩
  exact ⟨⟨add_pos hx hy.1,
    (add_lt_add_right hy.2 x).trans (lt_sub_iff_add_lt.mp hx')⟩,hy⟩

theorem rightMean_integrable (h : ℝ) (hf : Integrable f (dx L)) :
    Integrable (rightMean h f) (dx (L-h)) := by
  have : IsFiniteMeasure (dx h) := by unfold dx; infer_instance
  exact (rightMean_integrable_prod h hf).integral_prod_left.smul h⁻¹

theorem rightMean_inner {x : ℝ} (hx : x ∈ Ioo 0 (L-h)) (hf : Integrable f (dx L)) :
    Integrable (fun y => f (x+y)) (dx h) := by
  have hp := (measurePreserving_add_left volume x).restrict_preimage
    (measurableSet_Ioo : MeasurableSet (Ioo 0 L))
  refine IntegrableOn.mono_set (hp.integrable_comp_of_integrable hf) ?_
  intro y hy
  exact ⟨add_pos hx.1 hy.1, (add_lt_add_right hy.2 x).trans (lt_sub_iff_add_lt.mp hx.2)⟩

theorem rightMean_difference_prod (hh : 0 ≤ h) (hf : Integrable f (dx L)) :
    Integrable (fun z : ℝ × ℝ => f (z.1+z.2) - f z.1) ((dx (L-h)).prod (dx h)) := by
  have : IsFiniteMeasure (dx h) := by unfold dx; infer_instance
  have hi : IntegrableOn f (Ioo 0 L) := hf
  exact (rightMean_integrable_prod h hf).sub
    ((hi.mono_set (Ioo_subset_Ioo le_rfl (sub_le_self L hh))).comp_fst (dx h))

theorem tv_average_difference (hh : 0 < h) (hl : h < L) (hr : 0 < ρ)
    (ht : tv L f ≤ ENNReal.ofReal ρ) :
    (∫ x in Ioo 0 (L-h), ∫ y in Ioo (0 : ℝ) h, ‖f (x+y) - f x‖) ≤ h^2 * ρ / 2 := by
  have hi := (rightMean_difference_prod hh.le (tv_slice_integrable ht)).norm
  unfold dx at hi
  rw [integral_integral_swap hi]
  have hy : IntegrableOn (fun y : ℝ => y * ρ) (Ioo 0 h) :=
    (continuous_id.mul continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine le_trans (setIntegral_mono_on hi.integral_prod_right hy measurableSet_Ioo ?_) ?_
  · intro y hY
    have hi' : IntegrableOn (fun x => ‖f (x+y) - f x‖) (Ioo 0 (L-y)) :=
      (tv_difference_integrable hY.1.le ht).norm
    refine le_trans ?_ (tv_translation hY.1 (hY.2.trans hl) hr ht)
    exact setIntegral_mono_set hi' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ hx => Ioo_subset_Ioo le_rfl (sub_le_sub_left hY.2.le L) hx)
  · rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hh.le, integral_id]
    exact le_of_eq (by ring)

theorem rightMean_sub_bound (hh : 0 < h) (hf : Integrable f (dx L))
    {x : ℝ} (hx : x ∈ Ioo 0 (L-h)) (u : State) :
    ‖rightMean h f x - u‖ ≤ h⁻¹ * ∫ y in Ioo (0 : ℝ) h, ‖f (x+y) - u‖ := by
  have hi : IntegrableOn (fun y => f (x+y)) (Ioo 0 h) := rightMean_inner hx hf
  have he : rightMean h f x - u = h⁻¹ • ∫ y in Ioo (0 : ℝ) h, f (x+y) - u := by
    rw [integral_sub hi (integrable_const u), setIntegral_const, measureReal_def,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hh.le, smul_sub,
      inv_smul_smul₀ hh.ne']
    rfl
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_pos.mpr hh).le

/-- L¹ error of interior right averaging, with the exact factor one half. -/
theorem rightMean_translation (hh : 0 < h) (hl : h < L) (hr : 0 < ρ)
    (ht : tv L f ≤ ENNReal.ofReal ρ) :
    (∫ x in Ioo 0 (L-h), ‖rightMean h f x - f x‖) ≤ h * ρ / 2 := by
  have hi : IntegrableOn f (Ioo 0 L) := tv_slice_integrable ht
  have hi' : IntegrableOn (fun x => ‖rightMean h f x - f x‖) (Ioo 0 (L-h)) :=
    ((rightMean_integrable h hi).sub
      (hi.mono_set (Ioo_subset_Ioo le_rfl (sub_le_self L hh.le)))).norm
  have hd := rightMean_difference_prod hh.le (tv_slice_integrable ht)
  unfold dx at hd
  refine le_trans (setIntegral_mono_on hi'
    (hd.integral_norm_prod_left.const_mul h⁻¹) measurableSet_Ioo
      (fun x hx => rightMean_sub_bound hh hi hx (f x))) ?_
  rw [integral_const_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (tv_average_difference hh hl hr ht)
    (inv_pos.mpr hh).le) ?_
  exact le_of_eq (by field_simp)

end Glass
