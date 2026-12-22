import TraceVelocity12

/-! The link between tracked spatial discontinuities and genuine
approximate jumps uses only measurability, the BV budget, and time
Lipschitz regularity. No entropy inequality is used. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Glass.JumpSign12
open New12
variable {L T t x r s ρ : ℝ} {U : Path} {u v p : State}

theorem dilation_measurable (hr : 0 < r)
    (hm : AEStronglyMeasurable (fun z : ℝ × ℝ => U z.1 z.2)
      (volume.restrict (strip (2*r) (2*r)))) :
    AEStronglyMeasurable (fun z : ℝ × ℝ => dilate r⁻¹ U z.1 z.2)
      (volume.restrict (strip 2 2)) := by
  have hvol : Measure.map (dilateMap r) volume = ENNReal.ofReal (r⁻¹^2) • volume := by
    let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
    change Measure.map (fun z : ℝ × ℝ => r • z) volume = _
    rw [Measure.map_addHaar_smul _ hr.ne',Module.finrank_prod,Module.finrank_self,
      abs_of_pos (by positivity),inv_pow]
  have hpre : dilateMap r ⁻¹' strip (2*r) (2*r) = strip 2 2 := by
    ext z
    simp only [strip,mem_preimage,dilateMap_apply,mem_prod,mem_Ioo,mul_comm 2 r,
      mul_pos_iff_of_pos_left hr,mul_lt_mul_iff_right₀ hr]
  have hmap : Measure.map (dilateMap r) (volume.restrict (strip 2 2)) =
      ENNReal.ofReal (r⁻¹^2) • volume.restrict (strip (2*r) (2*r)) := by
    rw [← Measure.restrict_smul,← hvol,Measure.restrict_map (dilateMap r).continuous.measurable
      (show MeasurableSet (strip (2*r) (2*r)) from measurableSet_Ioo.prod measurableSet_Ioo),hpre]
  have hq : QuasiMeasurePreserving (dilateMap r)
      (volume.restrict (strip 2 2)) (volume.restrict (strip (2*r) (2*r))) := by
    refine ⟨(dilateMap r).continuous.measurable,?_⟩
    rw [hmap]
    intro S hS
    rw [Measure.smul_apply,smul_eq_mul,hS,mul_zero]
  simpa only [Function.comp_def,dilateMap_apply,dilate,div_inv_eq_mul,mul_comm r]
    using hm.comp_quasiMeasurePreserving hq

theorem SliceTangent.tangent (h : SliceTangent U t x u v s)
    (hm : AEStronglyMeasurable (fun z : ℝ × ℝ => U z.1 z.2) (volume.restrict (strip L T)))
    (hb : Budget L T p ρ U) (ht : t ∈ Ioo 0 T) (hx : x ∈ Ioo 0 L) :
    Tangent U (t,x) (frontPath s (1-s) u v) := by
  let F := fun r (z : ℝ × ℝ) => zoom U (t,x) r z.1 z.2 - frontPath s (1-s) u v z.1 z.2
  have hν : volume.restrict (strip 2 2) = (dx 2).prod (dx 2) := by
    rw [Measure.volume_eq_prod,strip,dx,← Measure.prod_restrict]
  have : IsFiniteMeasure (dx 2) := by unfold dx; infer_instance
  have hlim : Tendsto (fun r => eLpNorm (F r) 1 (volume.restrict (strip 2 2)))
      (𝓝[>] 0) (𝓝 0) := by
    rw [hν]
    apply tendsto_order.2
    refine ⟨fun a ha => (not_lt.mpr bot_le ha).elim,?_⟩
    intro b hb'
    obtain ⟨a,ha,ha'⟩ := exists_between hb'
    let δ := a.toReal
    have hf : a ≠ ⊤ := (ha'.trans_le le_top).ne
    have hδ' : ENNReal.ofReal δ < b := (ENNReal.ofReal_toReal hf).trans_lt ha'
    have hpos : 0 < δ := ENNReal.toReal_pos ha.ne' hf
    filter_upwards [h _ (half_pos hpos),self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.1),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr ht.2)),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx.1),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hx.2))]
      with r hr₀ hr h₁ h₂ h₃ h₄
    change 0 < r at hr
    change r < T-t at h₂
    change r < L-x at h₄
    have ha := (sub_pos.mpr h₁).le
    have hc := (sub_pos.mpr h₃).le
    have hd : t-r+2*r ≤ T := by linarith
    have he : x-r+2*r ≤ L := by linarith
    have hsub : cropRect (t-r) (x-r) (2*r) (2*r) ⊆ strip L T :=
      Set.prod_mono (Ioo_subset_Ioo ha hd) (Ioo_subset_Ioo hc he)
    have hzoom := dilation_measurable (U := crop U (t-r) (x-r)) hr
      ((hm.mono_measure (Measure.restrict_mono hsub le_rfl)).comp_quasiMeasurePreserving
        (crop_rect_preserving _ _ _ _).quasiMeasurePreserving)
    have hB := scale_budget (inv_pos.mpr hr) (crop_budget ha hc hd he hb)
    rw [show r⁻¹*(2*r) = 2 by field_simp] at hB
    have hf : Measurable (fun z : ℝ × ℝ => frontPath s (1-s) u v z.1 z.2) :=
      Measurable.ite (measurableSet_lt measurable_snd
        (measurable_const.add (measurable_const.mul measurable_fst))) measurable_const measurable_const
    have hme : AEStronglyMeasurable (F r) ((dx 2).prod (dx 2)) := by
      rw [← hν]
      exact hzoom.sub hf.aestronglyMeasurable
    have hu : ∀ᵐ q ∂dx 2, (∫ y, ‖F r (q,y)‖ ∂dx 2) ≤ δ/2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq using hr₀ q (Ioo_subset_Icc_self hq)
    have hi : Integrable (F r) ((dx 2).prod (dx 2)) := by
      refine (integrable_prod_iff hme).mpr ⟨?_,(integrable_const (δ/2)).mono'
        hme.norm.integral_prod_right' ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
        exact (hB.1 q (Ioo_subset_Icc_self hq)).1.sub (step_int 2 (1-s+s*q) u v)
      filter_upwards [hu] with q hq
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hq
    refine lt_of_le_of_lt ?_ hδ'
    rw [eLpNorm_one_eq_lintegral_enorm hme,← ofReal_integral_norm_eq_lintegral_enorm hi,
      integral_prod _ hi.norm]
    apply ENNReal.ofReal_le_ofReal
    refine (integral_mono_ae hi.norm.integral_prod_left (integrable_const (δ/2)) hu).trans_eq ?_
    rw [dx,setIntegral_const,Real.volume_real_Ioo_of_le (by norm_num),smul_eq_mul,sub_zero]
    ring
  exact tendstoInMeasure_of_tendsto_eLpNorm (one_ne_zero : (1 : ENNReal) ≠ 0) hlim

end Glass.JumpSign12
