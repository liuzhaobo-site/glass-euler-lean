import Paper.Sections.MeanLaw
import Paper.Sections.Moment

/-! Comparison of the original entropy trace with its right-averaged
state approximation on the interior strip. -/

open MeasureTheory Set Filter Metric
namespace Glass

variable {γ r : ℝ} {p : State}

theorem mean_trace_integrable {L h : ℝ} {f : Profile}
    (hg : 1 < γ) (hK : closedBall p r ⊆ {u | Physical γ u}) (hh : 0 < h) (hl : h < L)
    (hf : Integrable f (dx L)) (hb : ∀ᵐ x ∂dx L, f x ∈ closedBall p r)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Integrable (fun x => ψ x * entropy γ (rightMean h f x)) (dx (L-h)) := by
  have hm := mean_range hh hl hf hb
  have hc := (rightMean_ac hh.le hl.le hf).continuousOn
  rw [uIcc_of_le (sub_nonneg.mpr hl.le)] at hm hc
  have hs := ((entropy_smooth hg).continuousOn.mono hK).comp hc hm
  exact (hψ.continuousOn.mul hs).integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem local_entropy_integrable {L : ℝ} {f : Profile}
    (hg : 1 < γ) (hK : closedBall p r ⊆ {u | Physical γ u})
    (hf : Integrable f (dx L)) (hb : ∀ᵐ x ∂dx L, f x ∈ closedBall p r) :
    Integrable (fun x => entropy γ (f x)) (dx L) := by
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  obtain ⟨A,hA⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn
    ((entropy_smooth hg).continuousOn.mono hK)
  exact (integrable_const A).mono'
    ((entropy_measurable γ).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
    (hb.mono fun x hx => hA _ hx)

theorem mean_trace_error (hg : 1 < γ) (hK : closedBall p r ⊆ {u | Physical γ u}) :
    ∃ B : ℝ, 0 < B ∧ ∀ L ρ h : ℝ, 0 < ρ → ρ ≤ r → 0 < h → h < L →
      ∀ f, Near L p ρ f → ∀ ψ : ℝ → ℝ, Continuous ψ → tsupport ψ ⊆ Ioo 0 (L-h) →
      (∀ x, ψ x ∈ Icc (0 : ℝ) 1) →
      |(∫ x, ψ x * entropy γ (f x) ∂dx L) -
        (∫ x, ψ x * entropy γ (rightMean h f x) ∂dx (L-h))| ≤ B*h*ρ := by
  have hd : ContDiffOn ℝ 1 (entropy γ) {u | Physical γ u} :=
    (entropy_smooth hg).of_le (by decide)
  obtain ⟨M,hM⟩ := ((hd.locallyLipschitzOn (physical_convex hg)).mono
    hK).exists_lipschitzOnWith_of_compact (isCompact_closedBall p r)
  refine ⟨(M : ℝ)/2 + 1, by positivity, ?_⟩
  intro L ρ h hρ hρr hh hl f hf ψ hψ hs hψb
  have hb : ∀ᵐ x ∂dx L, f x ∈ closedBall p r := by
    filter_upwards [near_ae hρ.le hf] with x hx
    rw [mem_closedBall, dist_eq_norm]
    exact hx.trans hρr
  have hi := mean_trace_integrable hg hK hh hl hf.1 hb hψ
  have hsub : Ioo 0 (L-h) ⊆ Ioo 0 L := Ioo_subset_Ioo le_rfl (sub_le_self L hh.le)
  have hmeas : dx (L-h) ≤ dx L := Measure.restrict_mono hsub le_rfl
  have hi' : Integrable (fun x => ψ x * entropy γ (f x)) (dx (L-h)) :=
    ((local_entropy_integrable hg hK hf.1 hb).mono_measure hmeas).bdd_mul
      hψ.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hψb x).1]
        exact (hψb x).2)
  have he : (∫ x, ψ x * entropy γ (f x) ∂dx L) =
      ∫ x, ψ x * entropy γ (f x) ∂dx (L-h) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub
    exact fun x hx => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport
      (mt (@hs x) hx.2)) _
  have hdiff := ((rightMean_integrable h hf.1).sub (hf.1.mono_measure hmeas)).norm
  have hm := mean_range hh hl hf.1 hb
  rw [uIcc_of_le (sub_nonneg.mpr hl.le)] at hm
  rw [he, ← integral_sub hi' hi, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hi'.sub hi).norm (hdiff.const_mul (M : ℝ)) ?_).trans ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub hb] with x hx hx'
    change ‖ψ x * entropy γ (f x) - ψ x * entropy γ (rightMean h f x)‖ ≤
      (M : ℝ) * ‖rightMean h f x - f x‖
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hψb x).1, norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψb x).2).trans
      (hM.norm_sub_le (hm (Ioo_subset_Icc_self hx)) hx')
  · have ht : tv L f ≤ ENNReal.ofReal ρ := (le_add_left le_rfl).trans hf.2
    simp only [Pi.sub_apply, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (rightMean_translation hh hl hρ ht) M.coe_nonneg).trans ?_
    linarith only [mul_pos hh hρ]

end Glass
