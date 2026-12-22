import Paper.Sections.MeanZero

/-! §9.3. Differentiate spatial integrals with one full-measure set of
times for all right endpoints, using only the physical spatial interval. -/
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator NNReal Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H : ℝ} {W : ℝ → ℝ → GasMatrix} {L : ℝ≥0}

theorem interval_time (hH : 0 ≤ H) (hc : ∀ t ∈ Icc 0 H, Continuous (W t))
    (hl : ∀ x ∈ Icc (0:ℝ) 1, LipschitzOnWith L (fun t => W t x) (Icc 0 H)) :
    ∀ᵐ s ∂dx H, IntegrableOn (matrixTime W s) (Ioo 0 1) ∧
      ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun t => ∫ y in (0:ℝ)..x, W t y)
        (∫ y in (0:ℝ)..x, matrixTime W s y) s := by
  let f := fun y t : ℝ => W (projIcc 0 H hH t) (projIcc 0 1 zero_le_one y)
  have hf : Continuous (Function.uncurry f) := by
    have hw : ContinuousOn (Function.uncurry W) (Icc 0 H ×ˢ Icc (0:ℝ) 1) :=
      continuousOn_prod_of_continuousOn_lipschitzOnWith _ L
        (fun t ht => (hc t ht).continuousOn) hl
    let g : ℝ × ℝ → ℝ × ℝ := fun z =>
      (projIcc 0 H hH z.2,projIcc 0 1 zero_le_one z.1)
    have hg : Continuous g := (continuous_subtype_val.comp
      (continuous_projIcc.comp continuous_snd)).prodMk (continuous_subtype_val.comp
      (continuous_projIcc.comp continuous_fst))
    exact hw.comp_continuous hg fun _ => ⟨(projIcc 0 H hH _).2,(projIcc 0 1 zero_le_one _).2⟩
  have he (s) (hs : s ∈ Ioo 0 H) (y) (hy : y ∈ Icc (0:ℝ) 1) :
      f y =ᶠ[𝓝 s] (fun t => W t y) := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
    unfold f
    rw [projIcc_of_mem hH ht,projIcc_of_mem zero_le_one hy]
  have hm : ∀ᵐ s ∂dx H, ∀ᵐ y ∂dx 1, DifferentiableAt ℝ (f y) s := by
    have : IsFiniteMeasure (dx H) := by unfold dx; infer_instance
    have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
    refine (Measure.ae_ae_comm (μ := dx 1) (ν := dx H)
      (p := fun y s => DifferentiableAt ℝ (f y) s)
      (measurableSet_of_differentiableAt_with_param ℝ hf)).mp ?_
    unfold dx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy' := Ioo_subset_Icc_self hy
    have h : AbsolutelyContinuousOnInterval (fun t => W t y) 0 H := by
      apply LipschitzOnWith.absolutelyContinuousOnInterval (K := L)
      rw [uIcc_of_le hH]
      exact hl _ hy'
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae h.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with s hs hd
    rw [uIcc_of_le hH] at hd
    exact (hd (Ioo_subset_Icc_self hs)).congr_of_eventuallyEq (he s hs y hy')
  unfold dx at hm ⊢
  filter_upwards [hm,ae_restrict_mem measurableSet_Ioo] with s hd hs
  have hn := Icc_mem_nhds hs.1 hs.2
  have hall (x) (hx : x ∈ Icc (0:ℝ) 1) :
      IntegrableOn (matrixTime W s) (Ioo 0 x) ∧
      HasDerivAt (fun t => ∫ y in Ioo (0:ℝ) x, W t y)
        (∫ y in Ioo (0:ℝ) x, matrixTime W s y) s := by
    have hsub : Ioo 0 x ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo le_rfl hx.2
    apply hasDerivAt_integral_of_dominated_loc_of_lip (F := W) (F' := matrixTime W s)
      (bound := fun _ => (L : ℝ)) hn
    · filter_upwards [hn] with t ht using (hc t ht).aestronglyMeasurable
    · exact (hc s (Ioo_subset_Icc_self hs)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · have hh := (stronglyMeasurable_deriv_with_param hf).comp_measurable
        (measurable_id.prodMk (measurable_const (a := s)))
      refine hh.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact (he s hs y (Ioo_subset_Icc_self (hsub hy))).deriv_eq
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      simpa only [Real.nnabs_coe] using hl y (Ioo_subset_Icc_self (hsub hy))
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset hsub hd] with y hy hdy
      exact (hdy.congr_of_eventuallyEq (he s hs y (Ioo_subset_Icc_self (hsub hy))).symm).hasDerivAt
  refine ⟨(hall 1 (right_mem_Icc.mpr zero_le_one)).1,?_⟩
  intro x hx
  simp only [intervalIntegral.integral_of_le hx.1.le,integral_Ioc_eq_integral_Ioo]
  exact (hall x (Ioo_subset_Icc_self hx)).2

end Glass
