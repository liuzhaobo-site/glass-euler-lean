import Paper.Sections.TraceIdentity
import Paper.Sections.MeanStrip
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Stability on a fixed strip under slice-by-slice L¹ convergence. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace Glass

variable {γ L T : ℝ} {K : Set State} {U : Path} {V : ℕ → Path}

/-- Choose a jointly measurable version on the open strip, without changing
the spatial equivalence class at any time, even at the endpoints. -/
theorem time_measurable_rep (hL : 0 < L) (hf : TimeContinuous L T U) :
    ∃ W : Path, AEStronglyMeasurable (fun z : ℝ × ℝ => W z.1 z.2)
      (volume.restrict (strip L T)) ∧ ∀ t ∈ Icc 0 T, SliceEq L (W t) (U t) := by
  classical
  let d := fun n : ℕ => min (L/2) (1 / ((n : ℝ) + 1))
  have hd (n : ℕ) : 0 < d n := lt_min (by positivity) (by positivity)
  have hd' (n : ℕ) : d n < L := (min_le_left _ _).trans_lt (by linarith)
  have ht : Tendsto d atTop (𝓝 0) := by
    simpa only [min_eq_right (by positivity : (0:ℝ) ≤ L/2)] using
      (tendsto_const_nhds (x := L/2)).min (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let F := fun n : ℕ => (strip (L-d n) T).piecewise
    (fun z => rightMean (d n) (U z.1) z.2) (fun _ => (0 : State))
  have hF (n : ℕ) : StronglyMeasurable (F n) :=
    ((rightMean_strip_continuous (hd n) (hd' n) hf).measurable_piecewise
      continuousOn_const (measurableSet_Ioo.prod measurableSet_Ioo)).stronglyMeasurable
  let W : Path := fun t x => if t ∈ Ioo 0 T then
    limUnder atTop (fun n => F n (t,x)) else U t x
  refine ⟨W,?_,?_⟩
  · apply (StronglyMeasurable.limUnder (l := atTop) hF).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem (show MeasurableSet (strip L T) from
      measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    simp only [W,ite_eq_left hz.1]
  intro t h
  by_cases h' : t ∈ Ioo 0 T
  · have hi : IntervalIntegrable (U t) volume 0 L :=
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
    simp only [W,ite_eq_left h']
    apply Tendsto.limUnder_eq
    apply hconv.congr'
    filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hx.2))] with n hn
    have hx' : x + d n ∈ Ioo 0 L := ⟨add_pos hx.1 (hd n), by linarith⟩
    have hm' : (t,x) ∈ strip (L-d n) T := ⟨h',hx.1,lt_sub_iff_add_lt.mpr hx'.2⟩
    rw [show F n (t,x) = rightMean (d n) (U t) x from
      piecewise_eq_of_mem _ _ _ hm', rightMean_interval (hd n).le]
    simp only [Function.comp_apply]
    rw [intervalIntegral.integral_interval_sub_left
      (hi.mono_set (uIcc_subset_uIcc_left (hm hx')))
      (hi.mono_set (uIcc_subset_uIcc_left (hm hx)))]
  · simp only [W,ite_eq_right h',SliceEq,EventuallyEq.rfl]

/-- On a common compact range the convergence of the L¹ distances of
the slices implies convergence in spacetime L¹. -/
theorem strip_l1_limit (hc : IsCompact K) (hv : ∀ n, Admissible γ L T (V n))
    (hr : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, V n t x ∈ K)
    (hi : ∀ n, TimeContinuous L T (V n))
    (hu : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, U t x ∈ K)
    (hf : ∀ t ∈ Icc 0 T, Integrable (U t) (dx L))
    (hm : AEStronglyMeasurable (fun z : ℝ × ℝ => U z.1 z.2)
      (volume.restrict (strip L T)))
    (ht : ∀ t ∈ Icc 0 T, Tendsto (fun n => l1 L (V n t) (U t)) atTop (𝓝 0)) :
    (∀ n, IntegrableOn (fun z => V n z.1 z.2 - U z.1 z.2) (strip L T)) ∧
    Tendsto (fun n => ∫ z in strip L T, ‖V n z.1 z.2 - U z.1 z.2‖) atTop (𝓝 0) := by
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx T) := by unfold dx; infer_instance
  let F := fun (n : ℕ) (z : ℝ × ℝ) => V n z.1 z.2 - U z.1 z.2
  have he : volume.restrict (strip L T) = (dx T).prod (dx L) := by
    rw [Measure.volume_eq_prod, strip, dx, dx, ← Measure.prod_restrict]
  have hF (n : ℕ) : AEStronglyMeasurable (F n) ((dx T).prod (dx L)) := by
    rw [← he]
    exact (hv n).1.sub hm
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  have hs (n : ℕ) (t : ℝ) (h : t ∈ Icc 0 T) : Integrable (fun x => F n (t,x)) (dx L) :=
    (hi n t h).1.sub (hf t h)
  have hb (n : ℕ) : ∀ᵐ t ∂dx T, ‖∫ x, ‖F n (t,x)‖ ∂dx L‖ ≤ ∫ _x, (B+B) ∂dx L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
    have h := Ioo_subset_Icc_self ht'
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    apply integral_mono_ae (hs n t h).norm (integrable_const _)
    filter_upwards [hr n t h, hu t h] with x hx hy
    exact (norm_sub_le _ _).trans (add_le_add (hB _ hx) (hB _ hy))
  have hI (n : ℕ) : Integrable (F n) ((dx T).prod (dx L)) := by
    apply (integrable_prod_iff (hF n)).mpr
    refine ⟨?_, (integrable_const _).mono' (hF n).norm.integral_prod_right' (hb n)⟩
    exact ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht' =>
      hs n t (Ioo_subset_Icc_self ht'))
  unfold IntegrableOn
  rw [he]
  refine ⟨hI,?_⟩
  have hh : Tendsto (fun n => ∫ t, ∫ x, ‖F n (t,x)‖ ∂dx L ∂dx T) atTop
      (𝓝 (∫ _t, (0:ℝ) ∂dx T)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ∫ _x, (B+B) ∂dx L)
      (fun n => (hF n).norm.integral_prod_right') (integrable_const _) hb
    exact ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht' =>
      ht t (Ioo_subset_Icc_self ht'))
  rw [integral_zero] at hh
  apply hh.congr'
  exact Eventually.of_forall (fun n => (integral_prod _ (hI n).norm).symm)

/-- A subsequence converging at almost every spacetime point, with one
exceptional set for all subsequent tests. -/
theorem strip_ae_subsequence
    (hi : ∀ n, IntegrableOn (fun z => V n z.1 z.2 - U z.1 z.2) (strip L T))
    (ht : Tendsto (fun n => ∫ z in strip L T, ‖V n z.1 z.2 - U z.1 z.2‖) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ z ∂volume.restrict (strip L T),
      Tendsto (fun n => V (σ n) z.1 z.2) atTop (𝓝 (U z.1 z.2)) := by
  have h : TendstoInMeasure (volume.restrict (strip L T))
      (fun (n : ℕ) (z : ℝ × ℝ) => V n z.1 z.2) atTop (fun z => U z.1 z.2) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)
    have h' := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at h'
    apply h'.congr'
    filter_upwards with n
    exact (ofReal_integral_norm_eq_lintegral_enorm (hi n)).trans
      (eLpNorm_one_eq_lintegral_enorm (hi n).aestronglyMeasurable).symm
  exact h.exists_seq_tendsto_ae

/-- Stability of each weak pairing along an almost everywhere convergent
sequence, using continuity of both coefficients only on the physical range. -/
theorem weak_limit_ae (hg : 1 < γ) (hc : IsCompact K) (hk : K ⊆ {u | Physical γ u})
    (hv : ∀ n, Admissible γ L T (V n))
    (hr : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, V n t x ∈ K)
    (hi : ∀ n, TimeContinuous L T (V n))
    (ht : ∀ᵐ z ∂volume.restrict (strip L T),
      Tendsto (fun n => V n z.1 z.2) atTop (𝓝 (U z.1 z.2)))
    {E Q : State → ℝ} (he : ContDiffOn ℝ ∞ E {u | Physical γ u})
    (hq : ContinuousOn Q {u | Physical γ u}) {φ : Test} (hφ : IsTest L T φ) :
    Tendsto (fun n => weak L T (V n) E Q φ) atTop (𝓝 (weak L T U E Q φ)) := by
  have : IsFiniteMeasure (volume.restrict (strip L T)) := by
    rw [Measure.volume_eq_prod, strip, ← Measure.prod_restrict]
    infer_instance
  have hm (n : ℕ) := (trace_identity hg (hv n) (hi n) he hq hφ.1 hφ.2.1).1
  have hmem (n : ℕ) := strip_mem (hv n) hc.measurableSet (hr n)
  have hd (v : ℝ × ℝ) : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (he.continuousOn.mono hk)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (hq.mono hk)
  obtain ⟨C,hC⟩ := (hφ.2.1.fderiv_apply ℝ (1,0)).exists_bound_of_continuous (hd (1,0))
  obtain ⟨D,hD⟩ := (hφ.2.1.fderiv_apply ℝ (0,1)).exists_bound_of_continuous (hd (0,1))
  apply tendsto_integral_of_dominated_convergence (fun _ => A*C + B*D)
    (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
  · intro n
    filter_upwards [hmem n] with z hz
    unfold weakFn
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    exact add_le_add
      (mul_le_mul (hA _ hz) (hC z) (norm_nonneg _) ((norm_nonneg _).trans (hA _ hz)))
      (mul_le_mul (hB _ hz) (hD z) (norm_nonneg _) ((norm_nonneg _).trans (hB _ hz)))
  filter_upwards [ht, ae_all_iff.mpr hmem] with z hz hz'
  have hu := hc.isClosed.mem_of_tendsto hz (Eventually.of_forall hz')
  have hwithin := tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall hz'⟩
  have h₁ := (he.continuousOn.mono hk _ hu).tendsto.comp hwithin
  have h₂ := (hq.mono hk _ hu).tendsto.comp hwithin
  exact (h₁.mul_const _).add (h₂.mul_const _)

/-- If the supplied limit is already jointly measurable up to a spacetime
null set, then that very representative is admissible. -/
theorem admissible_closed_of_measurable (hg : 1 < γ)
    (hc : IsCompact K) (hk : K ⊆ {u | Physical γ u})
    (hv : ∀ n, Admissible γ L T (V n))
    (hr : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, V n t x ∈ K)
    (hi : ∀ n, TimeContinuous L T (V n))
    (hu : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, U t x ∈ K)
    (hf : ∀ t ∈ Icc 0 T, Integrable (U t) (dx L))
    (hm : AEStronglyMeasurable (fun z : ℝ × ℝ => U z.1 z.2)
      (volume.restrict (strip L T)))
    (ht : ∀ t ∈ Icc 0 T, Tendsto (fun n => l1 L (V n t) (U t)) atTop (𝓝 0)) :
    Admissible γ L T U := by
  obtain ⟨hI,hl⟩ := strip_l1_limit hc hv hr hi hu hf hm ht
  obtain ⟨σ,_,hσ⟩ := strip_ae_subsequence hI hl
  have hlim {E Q : State → ℝ} := weak_limit_ae (E := E) (Q := Q) (V := fun n => V (σ n)) hg hc hk
    (fun n => hv (σ n)) (fun n => hr (σ n)) (fun n => hi (σ n)) hσ
  refine ⟨hm, ⟨K,hc,hk,hu⟩, ?_, ?_⟩
  · intro i φ hφ
    have he : ContDiffOn ℝ ∞ (fun u : State => u i) {u | Physical γ u} :=
      (EuclideanSpace.proj i : State →L[ℝ] ℝ).contDiff.contDiffOn
    have hq : ContinuousOn (fun u : State => flux γ u i) {u | Physical γ u} :=
      ((contDiffOn_piLp _).mp (flux_smooth γ) i).continuousOn
    exact tendsto_nhds_unique (hlim he hq hφ)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((hv (σ n)).2.2.1 i φ hφ).symm))
  intro E Q hp φ hφ hn
  exact ge_of_tendsto (hlim hp.1 hp.2.1.continuousOn hφ)
    (Eventually.of_forall fun n => (hv (σ n)).2.2.2 E Q hp φ hφ hn)

/-- Fixed-strip closure for strong spatial traces. Slice-wise equivalence
alone does not provide joint measurability of an arbitrary representative. -/
theorem admissible_closed {γ L T : ℝ} (hg : 1 < γ) (hL : 0 < L) (_hT : 0 < T)
    {K : Set State} (hc : IsCompact K) (hk : K ⊆ {u | Physical γ u})
    {V : ℕ → Path} {U : Path} (hv : ∀ n, Admissible γ L T (V n))
    (hr : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, V n t x ∈ K)
    (hi : ∀ n, TimeContinuous L T (V n))
    (hu : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, U t x ∈ K)
    (hf : TimeContinuous L T U)
    (ht : ∀ t ∈ Icc 0 T, Tendsto (fun n => l1 L (V n t) (U t)) atTop (𝓝 0)) :
    ∃ W, Admissible γ L T W ∧ ∀ t ∈ Icc 0 T, SliceEq L (W t) (U t) := by
  obtain ⟨W,hm,hw⟩ := time_measurable_rep hL hf
  refine ⟨W, admissible_closed_of_measurable hg hc hk hv hr hi ?_ ?_ hm ?_, hw⟩
  · intro t ht'
    have he : W t =ᵐ[dx L] U t := hw t ht'
    filter_upwards [he,hu t ht'] with x hx hx'
    rwa [hx]
  · intro t ht'
    have he : W t =ᵐ[dx L] U t := hw t ht'
    exact (hf t ht').1.congr he.symm
  · intro t ht'
    have he : W t =ᵐ[dx L] U t := hw t ht'
    apply (ht t ht').congr'
    filter_upwards with n
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]

end Glass
