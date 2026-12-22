import MeanPairing12
import SignedTrace12
import EntropyRep12

/-! From the spatial formula at almost every time to a space-time identity.
There is no separate measurability assumption on the time-dependent sum. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff
namespace Glass.JumpSign12
open EntropyLocal12
variable {γ L T ρ : ℝ} {p : State} {U : Path} {μ : Measure Plane}
  {M : ℝ → ℝ → ℝ} {φ : Test}

theorem pair_limit (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T)
    (hr : 0 < ρ) (hk : closedBall p ρ ⊆ {u | Physical γ u})
    (hb : Budget L T p ρ U) (hu : Admissible γ L T U)
    (hm : VariationMeasure L T (entField γ U) (1,0) μ) (hp : IsTest L T φ) :
    Tendsto (fun h => ∫ t, pairRate γ L U φ h t ∂dx T)
      (𝓝[>] 0) (𝓝 (∫ z, φ z ∂μ)) := by
  let w : Test := fun z => fderiv ℝ φ z (1,0)
  let F : Test := fun z => entropy γ (U z.1 z.2) * w z
  have hc : Continuous w := (hp.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hw : HasCompactSupport w := hp.2.1.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_fderiv_apply_subset ℝ (1,0))
  obtain ⟨A,hA⟩ := hw.exists_bound_of_continuous hc
  have hA' : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hU : Conserved γ L T U := ⟨hu.1,hu.2.1,hu.2.2.1⟩
  have hi : IntegrableOn F (strip L T) := strip_integrable hu (entropy_measurable γ)
    (entropy_smooth hg).continuousOn hc
  rw [entropy_rep hg hu hm hp]
  change Tendsto _ _ (𝓝 (-(∫ z in strip L T, F z)))
  have hμ : volume.restrict (strip L T) = (dx T).prod (dx L) := by
    rw [Measure.volume_eq_prod,strip,dx,dx,← Measure.prod_restrict]
  have : IsFiniteMeasure (dx T) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  rw [IntegrableOn,hμ] at hi
  rw [hμ,integral_prod F hi]
  obtain ⟨B,_,err⟩ := signed_trace_error hg hk
  have ht : Tendsto (fun h : ℝ => T*(A*(B*h*ρ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).const_mul
      B).mul_const ρ).const_mul A).const_mul T
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [Ioo_mem_nhdsGT hL,derivative_support hL hp] with h hh hs
  obtain ⟨_,hI,he⟩ := paired hg hT hr hk hb hU hp hh.1 hh.2
  rw [he,neg_sub_neg,← integral_sub hi.integral_prod_left hI]
  refine (norm_integral_le_of_norm_le (g := fun _ => A*(B*h*ρ)) (integrable_const _) ?_).trans_eq ?_
  · filter_upwards [show ∀ᵐ t ∂dx T, t ∈ Ioo 0 T from ae_restrict_mem measurableSet_Ioo] with t ht
    have hψ : Continuous (fun x => w (t,x)) := hc.comp (continuous_const.prodMk continuous_id)
    have e := err L ρ h hr le_rfl hh.1 hh.2 _ (hb.2 t (Ioo_subset_Icc_self ht))
      _ hψ (hs t) A hA' (fun x => hA (t,x))
    simp only [Pi.sub_apply,F,pairTrace,w,Real.norm_eq_abs]
    simpa only [w,mul_comm] using e
  rw [integral_const,smul_eq_mul,measureReal_def,dx,Measure.restrict_apply_univ,
    Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hT.le]

theorem entropy_slices (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T)
    (hr : 0 < ρ) (hk : closedBall p ρ ⊆ {u | Physical γ u})
    (hb : Budget L T p ρ U) (hu : Admissible γ L T U)
    (hm : VariationMeasure L T (entField γ U) (1,0) μ)
    (h : ∀ᵐ t ∂dx T, ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo 0 L → Tendsto (fun h => rate γ L U ψ h t) (𝓝[>] 0)
        (𝓝 (∑' x, ψ x * M t x))) {φ : Test} (hp : IsTest L T φ) :
    Integrable (fun t => ∑' x, φ (t,x) * M t x) (dx T) ∧
      (∫ z, φ z ∂μ) = ∫ t, ∑' x, φ (t,x) * M t x ∂dx T := by
  classical
  have : IsFiniteMeasure (dx T) := by unfold dx; infer_instance
  let f := fun t => ∑' x, φ (t,x) * M t x
  let R := fun w => if w ∈ Ioo 0 L then pairRate γ L U φ w else 0
  have hU : Conserved γ L T U := ⟨hu.1,hu.2.1,hu.2.2.1⟩
  have he : R =ᶠ[𝓝[>] 0] pairRate γ L U φ := by
    filter_upwards [Ioo_mem_nhdsGT hL] with w hw using if_pos hw
  have hr' : ∀ w, AEStronglyMeasurable (R w) (dx T) := by
    intro w
    unfold R
    split
    · next hw => exact (paired hg hT hr hk hb hU hp hw.1 hw.2).1.aestronglyMeasurable
    exact aestronglyMeasurable_zero
  have ht : ∀ᵐ t ∂dx T, Tendsto (fun w => R w t) (𝓝[>] 0) (𝓝 (f t)) := by
    filter_upwards [h] with t h'
    obtain ⟨hd,hc,hs,_⟩ := test_slice hp t
    exact (h' _ hd.continuous hc hs).congr' (he.mono fun w hw => congrFun hw.symm t)
  obtain ⟨B,hB⟩ := paired_bound hg hr hk hb hp
  have hdom (t) (ht : t ∈ Ioo 0 T) : ∀ᶠ w in 𝓝[>] 0, ‖R w t‖ ≤ B := by
    filter_upwards [he,Ioo_mem_nhdsGT hL] with w hw hw'
    rw [hw]
    exact hB w hw'.1 hw'.2 t (Ioo_subset_Icc_self ht)
  have hbound : ∀ᶠ w in 𝓝[>] 0, ∀ᵐ t ∂dx T, ‖R w t‖ ≤ B := by
    filter_upwards [he,Ioo_mem_nhdsGT hL] with w hw hw'
    rw [hw]
    filter_upwards [show ∀ᵐ t ∂dx T, t ∈ Ioo 0 T from ae_restrict_mem measurableSet_Ioo]
      with t ht' using hB w hw'.1 hw'.2 t (Ioo_subset_Icc_self ht')
  refine ⟨(integrable_const B).mono' (aestronglyMeasurable_of_tendsto_ae _ hr' ht) ?_,?_⟩
  · filter_upwards [ht,show ∀ᵐ t ∂dx T, t ∈ Ioo 0 T from ae_restrict_mem measurableSet_Ioo]
      with t ht' ht'' using le_of_tendsto ht'.norm (hdom t ht'')
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ => B) (Eventually.of_forall hr') hbound (integrable_const _) ht
  exact tendsto_nhds_unique (pair_limit hg hL hT hr hk hb hu hm hp)
    (hdct.congr' (he.mono fun w hw => by rw [hw]))

end Glass.JumpSign12
