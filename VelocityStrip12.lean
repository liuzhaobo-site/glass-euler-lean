import PressureShift12
import Paper.Sections.BookIntegrable
import VelocitySlice12

/-! Integrable quantities in the mixed difference identity. -/
noncomputable section
open Set Real MeasureTheory Filter Metric
namespace Glass.EntropyLocal12

variable {γ L T R h k ρ t : ℝ} {U : Path} {p : State}

theorem A_le (hh : 0 < h) (hl : h < L) (hr : 0 < ρ)
    (ht : Near L p ρ (U t)) {x : ℝ} (hx : x ∈ Ioo 0 (L-h)) :
    |A p h U t x| ≤ h*ρ := by
  have hv : ∀ᵐ x ∂dx L, U t x ∈ closedBall p ρ := by
    filter_upwards [near_ae hr.le ht] with y hy
    rwa [mem_closedBall,dist_eq_norm]
  have hy : x ∈ uIcc 0 (L-h) := by
    rw [uIcc_of_le (sub_nonneg.mpr hl.le)]
    exact Ioo_subset_Icc_self hx
  have hm := mean_range hh hl ht.1 hv hy
  rw [mem_closedBall,dist_eq_norm] at hm
  rw [A,abs_mul,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (rightMean h (U t) x-p) 0).trans hm) hh.le

theorem velocity_ae (hh : 0 < h) (hr : 0 < ρ)
    (ht : Near L p ρ (U t)) :
    ∀ᵐ x ∂dx (L-h), |V h U t x| ≤ 2*ρ := by
  have hf := near_ae hr.le ht
  have hm : MapsTo (fun x => x+h) (Ioo 0 (L-h)) (Ioo 0 L) :=
    fun _ hx => ⟨add_pos hx.1 hh,lt_sub_iff_add_lt.mp hx.2⟩
  have hf₁ := hf.filter_mono (ae_mono (Measure.restrict_mono
    (Ioo_subset_Ioo le_rfl (sub_le_self L hh.le)) le_rfl))
  have hf₂ := ((measurePreserving_add_right volume h).quasiMeasurePreserving.restrict hm).ae hf
  filter_upwards [hf₁,hf₂] with x hx hy
  refine (PiLp.norm_apply_le (U t (x+h) - U t x) 1).trans ?_
  exact (norm_sub_le_norm_sub_add_norm_sub _ p _).trans
    (by rw [norm_sub_rev p]; linarith only [hx,hy])

theorem velocity_slab (hh : 0 < h) (hu : Admissible γ L T U) :
    Integrable (fun z => V h U z.1 z.2) (slab (L-h) T) := by
  let c := (EuclideanSpace.proj 0 : State →L[ℝ] ℝ)
  have hi := (c.integrable_comp (meanSlope_strip_integrable hh.le hu)).const_mul h
  rw [slab_eq]
  exact hi.congr (Eventually.of_forall fun z => by
    change h*(h⁻¹*(-U z.1 z.2 1-(-U z.1 (z.2+h) 1))) = _
    rw [mul_inv_cancel_left₀ hh.ne']
    unfold V
    ring)

theorem V_strip (hh : 0 < h) (hr : 0 < ρ)
    (hu : Admissible γ L T U) (hb : Budget L T p ρ U) :
    Integrable (fun z => (V h U z.1 z.2)^2) (slab (L-h) T) := by
  have hi := velocity_slab hh hu
  have hF : IsFiniteMeasure (dx (L-h)) := by unfold dx; infer_instance
  have hm := hi.aestronglyMeasurable
  refine integrable_of_iterated_bound (by simp only [pow_two]; exact hm.mul hm)
    (hi.abs.const_mul (2*ρ)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  filter_upwards [velocity_ae hh hr (hb.2 t (Ioo_subset_Icc_self ht))] with x hx
  change ‖(V h U t x)^2‖ ≤ 2*ρ* |V h U t x|
  rw [Real.norm_eq_abs,pow_two,abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

theorem meanV_slab (hk : 0 < k) (hl : k < L) (hr : 0 < ρ) (hb : Budget L T p ρ U) :
    Integrable (fun z => rightMean k (U z.1) z.2 1) (slab (L-k) T) := by
  rw [slab_eq]
  have : IsFiniteMeasure (volume.restrict (strip (L-k) T)) := by
    rw [Measure.volume_eq_prod,strip,← Measure.prod_restrict]
    infer_instance
  have hs : MeasurableSet (strip (L-k) T) := measurableSet_Ioo.prod measurableSet_Ioo
  have hc := rightMean_strip_continuous hk hl hb.1
  have hh := (EuclideanSpace.proj 1 : State →L[ℝ] ℝ).continuous.comp_continuousOn hc
  refine (integrable_const (ρ+‖p‖)).mono' (hh.aestronglyMeasurable hs) ?_
  filter_upwards [ae_restrict_mem hs] with z hz
  have ht := hb.2 z.1 (Ioo_subset_Icc_self hz.1)
  have hv : ∀ᵐ y ∂dx L, U z.1 y ∈ closedBall p ρ := by
    filter_upwards [near_ae hr.le ht] with y hy
    rwa [mem_closedBall,dist_eq_norm]
  have hy : z.2 ∈ uIcc 0 (L-k) := by
    rw [uIcc_of_le (sub_nonneg.mpr hl.le)]
    exact Ioo_subset_Icc_self hz.2
  have hm := mean_range hk hl ht.1 hv hy
  rw [mem_closedBall,dist_eq_norm] at hm
  exact (PiLp.norm_apply_le _ 1).trans ((norm_le_norm_sub_add _ p).trans (by linarith))

end Glass.EntropyLocal12
