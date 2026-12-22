import Paper.Sections.WeakClosed
import Paper.Sections.ChainTime

/-! Joint continuity of the interior average and integrability of its entropy rate. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace Glass.TrainMesh12

variable {γ L T h : ℝ} {U : Path}

theorem rightMean_closed_time (hh : 0 < h) (hl : h < L) (hc : TimeContinuous L T U) :
    ContinuousOn (fun z => rightMean h (U z.1) z.2) (Icc (0:ℝ) T ×ˢ Ioo 0 (L-h)) := by
  intro z hz
  have ht : z.1 ∈ Icc 0 T := hz.1
  have hm : MapsTo Prod.fst (Icc (0:ℝ) T ×ˢ Ioo 0 (L-h)) (Icc 0 T) :=
    fun _ hw => hw.1
  have hn : MapsTo Prod.snd (Icc (0:ℝ) T ×ˢ Ioo 0 (L-h)) (Icc 0 (L-h)) :=
    fun _ hw => Ioo_subset_Icc_self hw.2
  have hspace := (rightMean_ac hh.le hl.le (hc z.1 ht).1).continuousOn
  rw [uIcc_of_le (sub_nonneg.mpr hl.le)] at hspace
  have hx := (hspace.comp continuousOn_snd hn) z hz
  have htime := (hc z.1 ht).2.comp
    (continuous_fst.continuousWithinAt.tendsto_nhdsWithin (x := z) hm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun w : ℝ × ℝ => h⁻¹ * l1 L (U w.1) (U z.1) +
      ‖rightMean h (U z.1) w.2 - rightMean h (U z.1) z.2‖) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw
    rw [← dist_eq_norm, ← dist_eq_norm]
    apply (dist_triangle _ (rightMean h (U z.1) w.2) _).trans
    rw [dist_eq_norm]
    exact add_le_add_left (rightMean_l1 hh hw.2 (hc w.1 (hm hw)).1 (hc z.1 ht).1) _
  · simpa only [mul_zero, zero_add, Function.comp_apply] using
      (htime.const_mul h⁻¹).add (tendsto_iff_norm_sub_tendsto_zero.mp hx)


/-- Joint Borel representative, preserving each time slice including endpoints.
Adapted from Glass.time_measurable_rep with a closed time interval. -/
theorem borel_rep (hL : 0 < L) (hf : TimeContinuous L T U) :
    ∃ W : Path, Measurable (Function.uncurry W) ∧
      ∀ t ∈ Icc 0 T, SliceEq L (W t) (U t) := by
  classical
  let d := fun n : ℕ => min (L/2) (1 / ((n : ℝ) + 1))
  have hd (n : ℕ) : 0 < d n := lt_min (by positivity) (by positivity)
  have hd' (n : ℕ) : d n < L := (min_le_left _ _).trans_lt (by linarith)
  have ht : Tendsto d atTop (𝓝 0) := by
    simpa only [min_eq_right (by positivity : (0:ℝ) ≤ L/2)] using
      (tendsto_const_nhds (x := L/2)).min (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let F := fun n : ℕ => (Icc (0:ℝ) T ×ˢ Ioo 0 (L-d n)).piecewise
    (fun z => rightMean (d n) (U z.1) z.2) (fun _ => (0 : State))
  have hF (n : ℕ) : StronglyMeasurable (F n) :=
    ((rightMean_closed_time (hd n) (hd' n) hf).measurable_piecewise
      continuousOn_const (measurableSet_Icc.prod measurableSet_Ioo)).stronglyMeasurable

  let W : Path := fun t x => limUnder atTop (fun n => F n (t,x))
  refine ⟨W,(StronglyMeasurable.limUnder (l := atTop) hF).measurable,?_⟩
  intro t h

  have hi : IntervalIntegrable (U t) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr (hf t h).1
  have hm {x : ℝ} (hx : x ∈ Ioo 0 L) : x ∈ uIcc 0 L := by
    rw [uIcc_of_le hL.le]
    exact Ioo_subset_Icc_self hx
  unfold SliceEq dx
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae hi.ae_hasDerivAt_integral] with x hx ha
  have hz : Tendsto d atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hd⟩
  have hconv := (ha (hm hx) 0 left_mem_uIcc).tendsto_slope_zero_right.comp hz
  unfold W
  apply Tendsto.limUnder_eq
  apply hconv.congr'
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hx.2))] with n hn
  have hx' : x + d n ∈ Ioo 0 L := ⟨add_pos hx.1 (hd n), by linarith⟩
  have hm' : (t,x) ∈ Icc (0:ℝ) T ×ˢ Ioo 0 (L-d n) := ⟨h,hx.1,lt_sub_iff_add_lt.mpr hx'.2⟩
  rw [show F n (t,x) = rightMean (d n) (U t) x from
    piecewise_eq_of_mem _ _ _ hm', rightMean_interval (hd n).le]
  simp only [Function.comp_apply]
  rw [intervalIntegral.integral_interval_sub_left
    (hi.mono_set (uIcc_subset_uIcc_left (hm hx')))
    (hi.mono_set (uIcc_subset_uIcc_left (hm hx)))]
end Glass.TrainMesh12
