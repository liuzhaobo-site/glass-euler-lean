import Paper.Sections.SpaceScale
import Paper.Sections.UnitWeak
import Paper.Sections.Variation

/-! §3, simultaneous dilation of space and time on an open strip. -/
noncomputable section
open MeasureTheory Set Filter
namespace Glass

variable {γ L T a : ℝ} {φ : Test} {U : Path}

def dilate (a : ℝ) (U : Path) : Path := fun t x => U (t/a) (x/a)

def dilateMap (a : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  a • ContinuousLinearMap.id ℝ (ℝ × ℝ)

theorem dilateMap_apply (a : ℝ) (z : ℝ × ℝ) : dilateMap a z = (a*z.1,a*z.2) := rfl

private def dilateHomeo (ha : 0 < a) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  Homeomorph.smul (Units.mk0 a ha.ne')

private theorem dilate_preimage (ha : 0 < a) (L T : ℝ) :
    dilateMap a ⁻¹' strip (a*L) (a*T) = strip L T := by
  ext z
  change (a*z.1 ∈ Ioo 0 (a*T) ∧ a*z.2 ∈ Ioo 0 (a*L)) ↔
    (z.1 ∈ Ioo 0 T ∧ z.2 ∈ Ioo 0 L)
  simp only [mem_Ioo, mul_pos_iff_of_pos_left ha, mul_lt_mul_iff_right₀ ha]

theorem dilate_test (ha : 0 < a) (hφ : IsTest (a*L) (a*T) φ) :
    IsTest L T (φ ∘ dilateMap a) := by
  refine ⟨hφ.1.comp (dilateMap a).contDiff, hφ.2.1.comp_homeomorph (dilateHomeo ha), ?_⟩
  rw [← dilate_preimage ha L T]
  exact (tsupport_comp_subset_preimage φ (dilateMap a).continuous).trans
    (preimage_mono hφ.2.2)

private theorem dilate_volume (ha : 0 < a) :
    Measure.map (dilateMap a) volume = ENNReal.ofReal (a⁻¹^2) • volume := by
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  change Measure.map (fun z : ℝ × ℝ => a • z) volume = _
  rw [Measure.map_addHaar_smul _ ha.ne', Module.finrank_prod, Module.finrank_self,
    abs_of_pos (by positivity), inv_pow]

theorem dilate_integral (ha : 0 < a) (L T : ℝ) (f : ℝ × ℝ → ℝ) :
    (∫ z in strip (a*L) (a*T), f z) = a^2 * ∫ z in strip L T, f (dilateMap a z) := by
  have he : (∫ y in strip (a*L) (a*T), f y ∂Measure.map (dilateMap a) volume) =
      ∫ x in dilateMap a ⁻¹' strip (a*L) (a*T), f (dilateMap a x) :=
    setIntegral_map_equiv (dilateHomeo ha).toMeasurableEquiv f _
  rw [dilate_preimage ha, dilate_volume ha, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at he
  rw [← he, ← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]

theorem dilate_weak (ha : 0 < a) (U : Path) (E Q : State → ℝ)
    (hφ : IsTest (a*L) (a*T) φ) :
    weak (a*L) (a*T) (dilate a U) E Q φ =
      a * weak L T U E Q (φ ∘ dilateMap a) := by
  unfold weak
  rw [dilate_integral ha, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hd := ((hφ.1.differentiable (by simp) _).hasFDerivAt.comp y
    (dilateMap a).hasFDerivAt).fderiv
  have hs (v : ℝ × ℝ) : dilateMap a v = a • v := rfl
  rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hs (1,0), hs (0,1), map_smul, map_smul]
  simp only [dilate, dilateMap_apply, mul_div_cancel_left₀ _ ha.ne', smul_eq_mul]
  ring

private theorem dilate_measurable (ha : 0 < a) (hu : Admissible γ L T U) :
    AEStronglyMeasurable (fun z : ℝ × ℝ => dilate a U z.1 z.2)
      (volume.restrict (strip (a*L) (a*T))) := by
  have hmap : Measure.map (dilateMap a) (volume.restrict (strip L T)) =
      ENNReal.ofReal (a⁻¹^2) • volume.restrict (strip (a*L) (a*T)) := by
    rw [← Measure.restrict_smul, ← dilate_volume ha, Measure.restrict_map
      (dilateMap a).continuous.measurable
      (show MeasurableSet (strip (a*L) (a*T)) from measurableSet_Ioo.prod measurableSet_Ioo),
      dilate_preimage ha]
  have hm : MeasurableEmbedding (dilateMap a) :=
    (dilateHomeo ha).toMeasurableEquiv.measurableEmbedding
  apply AEMeasurable.aestronglyMeasurable
  rw [← aemeasurable_smul_measure_iff (ENNReal.ofReal_pos.mpr
    (show (0:ℝ) < a⁻¹^2 by positivity)).ne', ← hmap, hm.aemeasurable_map_iff]
  simpa only [Function.comp_def, dilate, dilateMap_apply, mul_div_cancel_left₀ _ ha.ne']
    using hu.1.aemeasurable

theorem dilate_admissible (ha : 0 < a) (hu : Admissible γ L T U) :
    Admissible γ (a*L) (a*T) (dilate a U) := by
  refine ⟨dilate_measurable ha hu, ?_, ?_, ?_⟩
  · obtain ⟨K,hK,hp,hv⟩ := hu.2.1
    refine ⟨K,hK,hp,?_⟩
    intro t ht
    have ht' : t/a ∈ Icc 0 T :=
      ⟨div_nonneg ht.1 ha.le, (div_le_iff₀ ha).mpr (by rw [mul_comm]; exact ht.2)⟩
    exact scale_ae (P := fun x => U (t/a) x ∈ K) ha (hv _ ht')
  · intro i φ hφ
    rw [dilate_weak ha U _ _ hφ, hu.2.2.1 i _ (dilate_test ha hφ), mul_zero]
  · intro E Q he φ hφ hp
    rw [dilate_weak ha U _ _ hφ]
    exact mul_nonneg ha.le (hu.2.2.2 E Q he _ (dilate_test ha hφ) (fun _ => hp _))

end Glass
