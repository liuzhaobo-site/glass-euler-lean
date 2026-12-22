import Paper.Sections.Layers
import Paper.Sections.FrontIntegral
import Paper.Sections.Compact

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology NNReal
namespace Glass

variable {L T ρ : ℝ} {a s : ℝ → ℝ} {F : ℝ → State} {p : State}

theorem layer_integrable (ha : Continuous a) (hs : Continuous s) (t x : ℝ) :
    IntegrableOn (fun y => front (s y) (a y) t x) (Ioo (0:ℝ) 1) := by
  apply (integrable_const (1:ℝ)).mono'
  · exact (Measurable.ite (measurableSet_lt measurable_const
      (ha.add (hs.mul continuous_const)).measurable) measurable_const measurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun y => front_norm_le _ _ _ _

theorem layer_anti (ha : Continuous a) (hs : Continuous s) (t : ℝ) :
    Antitone (layer a s t) := by
  intro x z h
  apply integral_mono (layer_integrable ha hs t z) (layer_integrable ha hs t x)
  intro y
  unfold front
  dsimp only
  split_ifs <;> first | norm_num1; done | linarith

theorem layer_time (ha : Continuous a) (hs : Continuous s) {t : ℝ}
    (hm : StrictAntiOn (fun y => a y + s y*t) (Icc 0 1)) (x : ℝ) :
    ContinuousAt (fun r => layer a s r x) t := by
  have hn : Set.Subsingleton {y ∈ Ioo (0:ℝ) 1 | a y + s y*t = x} := by
    intro y hy z hz
    exact hm.injOn (Ioo_subset_Icc_self hy.1) (Ioo_subset_Icc_self hz.1) (hy.2.trans hz.2.symm)
  unfold ContinuousAt layer
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall fun r => (layer_integrable ha hs r x).aestronglyMeasurable
  · exact Eventually.of_forall fun r => Eventually.of_forall fun y => front_norm_le _ _ _ _
  · exact integrable_const _
  · have hn' : ∀ᵐ y ∂(volume : Measure ℝ), y ∉ {y ∈ Ioo (0:ℝ) 1 | a y + s y*t = x} :=
      ae_iff.mpr (by simpa [and_assoc] using hn.measure_zero volume)
    filter_upwards [ae_restrict_of_ae hn',ae_restrict_mem measurableSet_Ioo] with y hy hm
    have he : a y + s y*t ≠ x := fun h => hy ⟨hm,h⟩
    have hc : Continuous (fun r => a y + s y*r) := by fun_prop
    apply tendsto_const_nhds.congr'
    rcases he.lt_or_gt with h|h
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with r hr
      simp only [front,ite_eq_right (not_lt.mpr h.le),ite_eq_right (not_lt.mpr (le_of_lt hr))]
    · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with r hr
      simp only [front,ite_eq_left h,ite_eq_left hr]

theorem layer_budget (ha : Continuous a) (hs : Continuous s)
    (hm : ∀ t ∈ Icc 0 T, StrictAntiOn (fun y => a y + s y*t) (Icc 0 1))
    (hr : ∀ t x, layer a s t x ∈ Icc (0:ℝ) 1)
    {C : ℝ≥0} (hf : LipschitzOnWith C F (Icc 0 1)) (hp : ‖F 0 - p‖ + 2*C ≤ ρ) :
    Budget L T p ρ (fun t x => F (layer a s t x)) := by
  let U (t x : ℝ) := F (layer a s t x)
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hu (t x : ℝ) : ‖U t x - F 0‖ ≤ C := by
    have h := hf.norm_sub_le (hr t x) hz
    rw [sub_zero,Real.norm_of_nonneg (hr t x).1] at h
    exact h.trans (mul_le_of_le_one_right C.coe_nonneg (hr t x).2)
  have hn (t : ℝ) : Near L p ρ (U t) := by
    have htv : eVariationOn F (Icc (0:ℝ) 1) ≤ ENNReal.ofReal C := by
      have h := hf.comp_eVariationOn_le (mapsTo_id (Icc (0:ℝ) 1))
      simpa [eVariationOn_id_Icc] using h
    have hvar : eVariationOn (U t) (Ioo 0 L) ≤ ENNReal.ofReal C :=
      (eVariationOn.comp_le_of_antitoneOn F (layer a s t)
        ((layer_anti ha hs t).antitoneOn _) (fun x _ => hr t x)).trans htv
    have hd (x : ℝ) : ‖U t x - p‖ ≤ ‖F 0 - p‖ + C := by
      rw [← dist_eq_norm,add_comm]
      exact (dist_triangle _ (F 0) _).trans (by simp only [dist_eq_norm]; exact add_le_add (hu t x) le_rfl)
    exact near_limit (a := ‖F 0-p‖ + C) ⟨by positivity,by linarith [C.coe_nonneg]⟩ hd
      (hvar.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  refine ⟨fun t ht => ⟨(hn t).1,?_⟩,fun t _ => hn t⟩
  have hi : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  conv_rhs => rw [show (0:ℝ) = ∫ _ : ℝ, (0:ℝ) ∂dx L by simp]
  unfold l1
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 2*(C:ℝ))
  · exact Eventually.of_forall fun r => (((hn r).1.sub (hn t).1).norm.aestronglyMeasurable)
  · refine Eventually.of_forall fun r => Eventually.of_forall fun x => ?_
    change ‖‖U r x - U t x‖‖ ≤ _
    rw [norm_norm,← dist_eq_norm]
    apply (dist_triangle _ (F 0) _).trans
    rw [dist_comm (F 0),dist_eq_norm,dist_eq_norm]
    linarith [hu t x,hu r x]
  · exact integrable_const _
  · refine Eventually.of_forall fun x => ?_
    have h := (hf.continuousOn _ (hr t x)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨(layer_time ha hs (hm t ht) x).continuousWithinAt (s := Icc 0 T),
        Eventually.of_forall fun r => hr r x⟩)
    simpa only [sub_self,norm_zero,Function.comp_apply] using (h.sub_const (F (layer a s t x))).norm

end Glass
