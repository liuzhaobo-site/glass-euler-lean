import Paper.Defs.Euler
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set MeasureTheory Filter
open scoped ENNReal
namespace Glass

variable {L h ρ : ℝ} {f : Profile}

/-- The open interval itself, as an ordered subtype, avoids all endpoint choices. -/
theorem bv_slice_integrable (hf : BoundedVariationOn f (Ioo 0 L)) :
    Integrable f (dx L) := by
  change IntegrableOn f (Ioo 0 L)
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioo]
  let e : Ioo 0 L → ℝ := Subtype.val
  have he : BoundedVariationOn (f ∘ e) univ :=
    ne_top_of_le_ne_top hf (eVariationOn.comp_le_of_monotoneOn f e
      (fun _ _ _ _ h => h) (fun x _ => x.property))
  have : IsFiniteMeasure (volume.comap e) := by
    unfold e
    rw [isFiniteMeasure_iff, comap_subtype_coe_apply measurableSet_Ioo,
      image_univ, Subtype.range_val, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  exact he.integrable

/-- A finite essential variation gives an integrable original profile. -/
theorem tv_slice_integrable (ht : tv L f ≤ ENNReal.ofReal ρ) :
    Integrable f (dx L) := by
  have hfin := ht.trans_lt ENNReal.ofReal_lt_top
  unfold tv at hfin
  obtain ⟨g,hg⟩ := iInf_lt_iff.mp hfin
  exact (bv_slice_integrable (f := g.val) hg.ne).congr (Filter.EventuallyEq.symm g.property)

private theorem shift_mem (hh : 0 ≤ h) :
    MapsTo (fun x => x + h) (Ioo 0 (L-h)) (Ioo 0 L) :=
  fun _ hx => ⟨add_pos_of_pos_of_nonneg hx.1 hh, (lt_sub_iff_add_lt.mp hx.2)⟩

theorem shifted_slice_integrable (hh : 0 ≤ h) (hf : Integrable f (dx L)) :
    Integrable (fun x => f (x+h)) (dx (L-h)) := by
  have he : MeasurableEmbedding (fun x : ℝ => x+h) :=
    (Homeomorph.addRight h).isClosedEmbedding.measurableEmbedding
  have hi : IntegrableOn f (Ioo 0 L) := hf
  exact ((measurePreserving_add_right volume h).integrableOn_comp_preimage he |>.mpr hi).mono_set
    (shift_mem hh).subset_preimage

theorem tv_difference_integrable (hh : 0 ≤ h) (ht : tv L f ≤ ENNReal.ofReal ρ) :
    Integrable (fun x => f (x+h) - f x) (dx (L-h)) := by
  have hi : IntegrableOn f (Ioo 0 L) := tv_slice_integrable ht
  exact (shifted_slice_integrable hh hi).sub
    (hi.mono_set (Ioo_subset_Ioo le_rfl (sub_le_self L hh)))

private theorem shift_eq {g : Profile} (hh : 0 ≤ h) (hfg : SliceEq L f g) :
    (fun x => f (x+h)) =ᵐ[dx (L-h)] (fun x => g (x+h)) :=
  ((measurePreserving_add_right volume h).quasiMeasurePreserving.restrict
    (shift_mem hh)).ae_eq_comp hfg

/-- Translating a bounded monotone majorant leaves only two end intervals. -/
private theorem integral_translate_mono {v : ℝ → ℝ} {M : ℝ}
    (hm : Monotone v) (h₀ : ∀ x, 0 ≤ v x) (hu : ∀ x, v x ≤ M)
    (hh : 0 < h) :
    (∫ x in (0:ℝ)..(L-h), v (x+h) - v x) ≤ h * M := by
  have hi : ∀ a b : ℝ, IntervalIntegrable v volume a b := fun _ _ => hm.intervalIntegrable
  have hs : Monotone (fun x => v (x+h)) := fun _ _ hy => hm (add_le_add_left hy h)
  have hA := intervalIntegral.integral_add_adjacent_intervals (hi 0 h) (hi h L)
  have hB := intervalIntegral.integral_add_adjacent_intervals (hi 0 (L-h)) (hi (L-h) L)
  have hpos := intervalIntegral.integral_nonneg_of_forall (μ := volume) hh.le h₀
  have hup := intervalIntegral.integral_mono_on (sub_le_self L hh.le)
    (hi (L-h) L) (intervalIntegrable_const (c := M)) (fun x _ => hu x)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hup
  rw [intervalIntegral.integral_sub hs.intervalIntegrable (hi _ _),
    intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel]
  linarith

/-- Translation bound for the pointwise representative. -/
theorem bv_translation (hh : 0 < h) (hl : h < L)
    (hf : BoundedVariationOn f (Ioo 0 L)) :
    (∫ x in Ioo 0 (L-h), ‖f (x+h) - f x‖) ≤ h * (eVariationOn f (Ioo 0 L)).toReal := by
  let v : ℝ → ℝ := fun x => (eVariationOn f (Ioo 0 L ∩ Icc 0 x)).toReal
  have hm : Monotone v := by
    intro x y hxy
    exact ENNReal.toReal_mono (hf.mono inter_subset_left)
      (eVariationOn.mono _ (inter_subset_inter_right _ (Icc_subset_Icc le_rfl hxy)))
  have hu : ∀ x, v x ≤ (eVariationOn f (Ioo 0 L)).toReal :=
    fun _ => ENNReal.toReal_mono hf (eVariationOn.mono _ inter_subset_left)
  have hs : Monotone (fun x => v (x+h)) := fun _ _ hy => hm (add_le_add_left hy h)
  have h₀ : 0 ≤ L-h := (sub_pos.mpr hl).le
  have ht : tv L f ≤ ENNReal.ofReal (eVariationOn f (Ioo 0 L)).toReal := by
    rw [ENNReal.ofReal_toReal hf]
    unfold tv
    exact iInf_le (fun g : {g : Profile // SliceEq L f g} => eVariationOn g.val (Ioo 0 L))
      ⟨f, Filter.EventuallyEq.rfl⟩
  have hi : IntegrableOn (fun x => ‖f (x+h) - f x‖) (Ioo 0 (L-h)) :=
    (tv_difference_integrable hh.le ht).norm
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h₀]
  refine le_trans (intervalIntegral.integral_mono_on_of_le_Ioo h₀
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le h₀).mpr hi)
    (hs.intervalIntegrable.sub hm.intervalIntegrable) ?_)
    (integral_translate_mono hm (fun _ => ENNReal.toReal_nonneg) hu hh)
  intro x hx
  have hx' : x ∈ Ioo 0 L := Ioo_subset_Ioo le_rfl (sub_le_self L hh.le) hx
  have hx₁ : x ≤ x+h := le_add_of_nonneg_right hh.le
  have hvar : BoundedVariationOn f (Ioo 0 L ∩ Icc x (x+h)) := hf.mono inter_subset_left
  have hd := hvar.dist_le ⟨shift_mem hh.le hx, hx₁, le_rfl⟩ ⟨hx', le_rfl, hx₁⟩
  rw [dist_eq_norm_sub] at hd
  have heq := congrArg ENNReal.toReal (eVariationOn.Icc_add_Icc f hx.1.le hx₁ hx')
  rw [ENNReal.toReal_add (hf.mono inter_subset_left) hvar] at heq
  change ‖f (x+h) - f x‖ ≤ v (x+h) - v x
  unfold v
  linarith

/-- Essential BV translation estimate, independent of the chosen representative.
The integral is genuine by `tv_difference_integrable`. -/
theorem tv_translation (hh : 0 < h) (hl : h < L) (hr : 0 < ρ)
    (ht : tv L f ≤ ENNReal.ofReal ρ) :
    (∫ x in Ioo 0 (L-h), ‖f (x+h) - f x‖) ≤ h * ρ := by
  rw [mul_comm, ← div_le_iff₀ hh, ← ENNReal.ofReal_le_ofReal_iff hr.le]
  refine le_trans ?_ ht
  unfold tv
  apply le_iInf
  rintro ⟨g,hfg⟩
  change _ ≤ eVariationOn g (Ioo 0 L)
  by_cases hg : BoundedVariationOn g (Ioo 0 L)
  · rw [ENNReal.ofReal_le_iff_le_toReal hg, div_le_iff₀ hh, mul_comm]
    refine le_trans (le_of_eq ?_) (bv_translation hh hl hg)
    apply integral_congr_ae
    have he : f =ᵐ[dx (L-h)] g := Filter.Eventually.filter_mono
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl (sub_le_self L hh.le)) le_rfl)) hfg
    filter_upwards [he, shift_eq hh.le hfg] with x h₁ h₂
    exact congrArg norm (congrArg₂ (· - ·) h₂ h₁)
  · rw [not_ne_iff.mp hg]
    exact le_top

end Glass
