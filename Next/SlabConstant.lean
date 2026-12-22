import Next.SlabIntegral

open Set MeasureTheory Filter
namespace Glass

variable {L T : ℝ} {φ : Test}

theorem front_section_integrable (hφ : IsTest L T φ) (s a t : ℝ) :
    IntegrableOn (fun x => front s a t x * φ (t,x)) (Ioo (0:ℝ) L) := by
  have hc : Continuous (fun x => φ (t,x)) :=
    hφ.1.continuous.comp (continuous_const.prodMk continuous_id)
  have hm : Measurable (fun x => front s a t x) :=
    (front_measurable s a).comp (measurable_const.prodMk measurable_id)
  exact (hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).bdd_mul
    hm.aestronglyMeasurable (Eventually.of_forall fun x => front_norm_le s a t x)

/-- The stationary front at the right endpoint fills the whole spatial
interval. Only the section terms remain for a constant state on a slab. -/
theorem slab_constant (hφ : IsTest L T φ) {l r : ℝ}
    (hr : Icc l r ⊆ Icc (0:ℝ) T) (ho : l ≤ r) (E Q : ℝ) :
    IntegrableOn (fun z => E * fderiv ℝ φ z (1,0) + Q * fderiv ℝ φ z (0,1))
      (Ioo l r ×ˢ Ioo (0:ℝ) L) ∧
    (∫ z in Ioo l r ×ˢ Ioo (0:ℝ) L, E * fderiv ℝ φ z (1,0) + Q * fderiv ℝ φ z (0,1)) =
      E * ((∫ x in Ioo (0:ℝ) L, φ (r,x)) - (∫ x in Ioo (0:ℝ) L, φ (l,x))) := by
  let D := fun z => E * fderiv ℝ φ z (1,0) + Q * fderiv ℝ φ z (0,1)
  have he : EqOn (fun z => front 0 L z.1 z.2 * D z) D (Ioo l r ×ˢ Ioo (0:ℝ) L) := by
    intro z hz
    simp [front,hz.2.2]
  have hm : MeasurableSet (Ioo l r ×ˢ Ioo (0:ℝ) L) := measurableSet_Ioo.prod measurableSet_Ioo
  have hi := (front_integrable hφ 0 L E Q).mono_set (slab_subset hr ho)
  refine ⟨hi.congr_fun he hm,?_⟩
  have hv (t : ℝ) : (∫ x in Ioo (0:ℝ) L, front 0 L t x * φ (t,x)) =
      ∫ x in Ioo (0:ℝ) L, φ (t,x) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simp [front,hx.2]
  have hz (t : ℝ) : φ (t,L) = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl L) (hφ.2.2 h).2.2)
  refine (setIntegral_congr_fun hm he.symm).trans ((slab_front_integral hφ hr ho 0 L E Q).trans ?_)
  rw [hv r,hv l]
  simp only [zero_mul,add_zero,hz,integral_zero,mul_zero]

end Glass
