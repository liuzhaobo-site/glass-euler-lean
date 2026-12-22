import PressureTV12
import VelocityPair12

/-! Interior pressure differences are directly controlled by the
log-pressure directional variation, without estimates of any other
component of the gradient. -/
noncomputable section
open Set Real MeasureTheory Filter Metric
namespace Glass.EntropyLocal12

variable {γ L T h ρ r M J : ℝ} {U : Path} {p : State}

def slab (L T : ℝ) := (dx T).prod (dx L)

theorem slab_eq (L T : ℝ) : slab L T = volume.restrict (strip L T) := by
  rw [slab,dx,dx,Measure.prod_restrict,Measure.volume_eq_prod]
  rfl

theorem shift_slab {E : Type*} [NormedAddCommGroup E] {F : ℝ × ℝ → E}
    (hf : Integrable F (slab L T)) {R : ℝ} (hh : 0 ≤ h) (hl : R+h ≤ L) :
    Integrable (fun z => F (z.1,z.2+h)) (slab R T) := by
  rw [slab_eq] at hf ⊢
  have hm : MapsTo (Prod.map id (fun x : ℝ => x+h)) (strip R T) (strip L T) :=
    fun z hz => ⟨hz.1,add_pos_of_pos_of_nonneg hz.2.1 hh,(add_lt_add_left hz.2.2 _).trans_le hl⟩
  have hpres : MeasurePreserving (Prod.map id (fun x : ℝ => x+h))
      (volume : Measure (ℝ × ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (measurePreserving_add_right volume h)
  have hp := hpres.restrict_preimage
    (show MeasurableSet (strip L T) from measurableSet_Ioo.prod measurableSet_Ioo)
  exact IntegrableOn.mono_set (hp.integrable_comp_of_integrable hf) hm.subset_preimage

theorem sub_slab {E : Type*} [NormedAddCommGroup E] {F : ℝ × ℝ → E}
    (hf : Integrable F (slab L T)) {R : ℝ} (hl : R ≤ L) :
    Integrable F (slab R T) := by
  rw [slab_eq] at hf ⊢
  exact IntegrableOn.mono_set hf (Set.prod_mono (Subset.refl _) (Ioo_subset_Ioo le_rfl hl))

theorem log_integrable (hu : Admissible γ L T U) :
    Integrable (fun z => log (pressure γ (U z.1 z.2))) (slab L T) := by
  rw [slab_eq]
  obtain ⟨K,hK,hsub,hval⟩ := hu.2.1
  have hf : ContinuousOn (fun v => log (pressure γ v)) K :=
    ((pressure_smooth γ).continuousOn.mono hsub).log (fun v hv => (hsub hv).2.ne')
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn hf
  have : IsFiniteMeasure (volume.restrict (strip L T)) := by
    rw [Measure.volume_eq_prod, strip, ← Measure.prod_restrict]
    infer_instance
  have hp : Measurable (pressure γ) := by unfold pressure; fun_prop
  refine (integrable_const A).mono'
    (((Real.measurable_log.comp hp).comp_aemeasurable hu.1.aemeasurable).aestronglyMeasurable) ?_
  filter_upwards [strip_mem hu hK.measurableSet hval] with z hz
  exact hA _ hz

theorem pressure_integrable (hu : Admissible γ L T U) (hh : 0 < h) :
    Integrable (fun z => P γ h U z.1 z.2) (slab (L-h) T) := by
  rw [slab_eq]
  exact (EuclideanSpace.proj 1 : State →L[ℝ] ℝ).integrable_comp
    (meanSlope_strip_integrable hh.le hu)

theorem pressure_abs {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ M) (hb' : b ≤ M) :
    |a-b| ≤ M* |log b-log a| := by
  have side {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hm : u ≤ M) :
      u-v ≤ M* |log v-log u| := by
    have h := log_le_sub_one_of_pos (div_pos hv hu)
    rw [log_div hv.ne' hu.ne',le_sub_iff_add_le,le_div_iff₀ hu] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (abs_nonneg _))
    linarith only [h,mul_le_mul_of_nonneg_left (neg_le_abs (log v-log u)) hu.le]
  refine abs_le.mpr ⟨?_,side ha hb ha'⟩
  have h := side hb ha hb'
  rw [abs_sub_comm] at h
  linarith

theorem pressure_translate (hu : Admissible γ L T U) (hb : Budget L T p ρ U)
    (hρ : 0 < ρ) (hsmall : ρ ≤ r)
    (hK : closedBall p r ⊆ {v | Physical γ v})
    (hM : ∀ v ∈ closedBall p r, pressure γ v ≤ M)
    (hJ : PressureTV γ L T U J) (hh : 0 < h) (hl : h < L) :
    (∫ t, ∫ x, |P γ h U t x| ∂dx (L-h) ∂dx T) ≤ M*J := by
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᵐ x ∂dx L, U t x ∈ closedBall p r := by
    filter_upwards [near_ae hρ.le (hb.2 t ht)] with x hx
    rw [mem_closedBall,dist_eq_norm]
    exact hx.trans hsmall
  have hM₀ : 0 ≤ M := by
    have hp := mem_closedBall_self (hρ.le.trans hsmall) (x := p)
    exact (hK hp).2.le.trans (hM p hp)
  have h₁ := log_integrable hu
  have h₂ := (shift_slab h₁ hh.le (sub_add_cancel L h).le).sub
    (sub_slab h₁ (sub_le_self L hh.le))
  have h₃ := pressure_integrable hu hh
  have : IsFiniteMeasure (dx (L-h)) := by unfold dx; infer_instance
  have hz : IsFiniteMeasure (dx T) := by unfold dx; infer_instance
  unfold slab at h₂ h₃
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left (hJ h hh hl)
    (show 0 ≤ h⁻¹*M by positivity)) (le_of_eq ?_))
  · rw [← integral_const_mul]
    refine integral_mono_ae h₃.abs.integral_prod_left
      (h₂.abs.integral_prod_left.const_mul _) ?_
    filter_upwards [h₂.prod_right_ae,h₃.prod_right_ae,ae_restrict_mem measurableSet_Ioo]
      with t ht ht' ht₀
    rw [← integral_const_mul]
    refine integral_mono_ae ht'.abs (ht.abs.const_mul _) ?_
    have hf := hv t (Ioo_subset_Icc_self ht₀)
    have hm : MapsTo (fun x => x+h) (Ioo 0 (L-h)) (Ioo 0 L) :=
      fun _ hx => ⟨add_pos hx.1 hh,lt_sub_iff_add_lt.mp hx.2⟩
    have hf₁ := hf.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Ioo le_rfl (sub_le_self L hh.le)) le_rfl))
    have hf₂ := ((measurePreserving_add_right volume h).quasiMeasurePreserving.restrict hm).ae hf
    filter_upwards [hf₁,hf₂] with x hx hy
    change |P γ h U t x| ≤ h⁻¹*M* |log (pressure γ (U t (x+h)))-log (pressure γ (U t x))|
    rw [P,abs_mul,abs_of_pos (inv_pos.mpr hh),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (pressure_abs (hK hx).2 (hK hy).2 (hM _ hx) (hM _ hy)) (inv_pos.mpr hh).le
  field_simp

end Glass.EntropyLocal12

