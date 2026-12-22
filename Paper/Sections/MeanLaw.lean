import Paper.Sections.Primitive
import Paper.Sections.Evolution
import Paper.Sections.Residual

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff
namespace Glass

variable {γ L T h r : ℝ} {U : Path} {p : State} {f : Profile}

/-- One spatial exceptional set suffices for the entire time interval. -/
theorem mean_evolution (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hh : 0 < h)
    (hu : Admissible γ L T U) (hc : TimeContinuous L T U) :
    ∀ᵐ x ∂dx (L-h), AbsolutelyContinuousOnInterval (fun t => rightMean h (U t) x) 0 T ∧
      ∀ᵐ t ∂dx T, HasDerivAt (fun r => rightMean h (U r) x) (meanSlope γ h U t x) t :=
  mean_time_ac hT hh hu hc (fun _ ht =>
    mean_increment hg hL hT hh hu hc (left_mem_Icc.mpr hT.le) ht ht.1)

theorem mean_range (hh : 0 < h) (hl : h < L) (hf : Integrable f (dx L))
    (hb : ∀ᵐ x ∂dx L, f x ∈ closedBall p r) :
    MapsTo (rightMean h f) (uIcc 0 (L-h)) (closedBall p r) := by
  have hpos := sub_pos.mpr hl
  have hc := (rightMean_ac hh.le hl.le hf).continuousOn
  rw [uIcc_of_le hpos.le, ← closure_Ioo hpos.ne] at hc ⊢
  have hm : MapsTo (rightMean h f) (Ioo 0 (L-h)) (closedBall p r) := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    refine (rightMean_sub_bound hh hf hx p).trans ?_
    have : IsFiniteMeasure (dx h) := by unfold dx; infer_instance
    have h := integral_mono_ae ((rightMean_inner hx hf).sub (integrable_const p)).norm
      (integrable_const r) ((window_ae hx hb).mono fun y hy => by
        simpa only [mem_closedBall,dist_eq_norm,Pi.sub_apply] using hy)
    refine (mul_le_mul_of_nonneg_left h (inv_pos.mpr hh).le).trans_eq ?_
    rw [integral_const, smul_eq_mul, measureReal_def, dx, Measure.restrict_apply_univ,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hh.le, inv_mul_cancel_left₀ hh.ne']
  simpa only [isClosed_closedBall.closure_eq] using hm.closure_of_continuousOn hc

def meanDS (γ h : ℝ) (f : Profile) := fderiv ℝ (entropy γ) ∘ rightMean h f

theorem mean_ac_pair (hg : 1 < γ) (hh : 0 < h) (hl : h < L)
    (hK : closedBall p r ⊆ {u | Physical γ u})
    (hf : Integrable f (dx L)) (hb : ∀ᵐ x ∂dx L, f x ∈ closedBall p r) :
    AbsolutelyContinuousOnInterval (meanDS γ h f) 0 (L-h) ∧
    AbsolutelyContinuousOnInterval (fluxResidual γ h f) 0 (L-h) := by
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have hc : ContDiffOn ℝ 1 (fderiv ℝ (entropy γ)) {u | Physical γ u} :=
    (entropy_smooth hg).fderiv_of_isOpen (physical_open hg) (by decide)
  have hd : ContDiffOn ℝ 1 (flux γ) {u | Physical γ u} :=
    (flux_smooth γ).of_le (by decide)
  obtain ⟨_,h₁⟩ := ((hc.locallyLipschitzOn (physical_convex hg)).mono
    hK).exists_lipschitzOnWith_of_compact (isCompact_closedBall p r)
  obtain ⟨_,h₂⟩ := ((hd.locallyLipschitzOn (physical_convex hg)).mono
    hK).exists_lipschitzOnWith_of_compact (isCompact_closedBall p r)
  have hmap := mean_range hh hl hf hb
  have hac := rightMean_ac hh.le hl.le hf
  exact ⟨h₁.comp_absolutelyContinuousOnInterval hmap hac,
    (rightMean_ac hh.le hl.le (local_flux_integrable hK hf hb)).sub
      (h₂.comp_absolutelyContinuousOnInterval hmap hac)⟩

theorem mean_cancellation (hg : 1 < γ) (hh : 0 < h) (hl : h < L)
    (hK : closedBall p r ⊆ {u | Physical γ u}) (t : ℝ)
    (hf : Integrable (U t) (dx L)) (hb : ∀ᵐ x ∂dx L, U t x ∈ closedBall p r) :
    ∀ᵐ x ∂dx (L-h), meanDS γ h (U t) x (meanSlope γ h U t x) =
      -meanDS γ h (U t) x (deriv (fluxResidual γ h (U t)) x) := by
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    rightMean_hasDerivAt hh.le hl.le hf,
    rightMean_hasDerivAt hh.le hl.le (local_flux_integrable hK hf hb)] with x hx hv hw
  have hp := hK (mean_range hh hl hf hb (show x ∈ uIcc 0 (L-h) from
    by rw [uIcc_of_le (sub_nonneg.mpr hl.le)]; exact Ioo_subset_Icc_self hx))
  have hr := (hw.sub ((flux_diff hp).hasFDerivAt.comp_hasDerivAt x hv)).deriv
  have hz := DFunLike.congr_fun (entropy_flux_zero hg hp)
    (h⁻¹ • (U t (x+h) - U t x))
  rw [ContinuousLinearMap.comp_apply, zero_apply] at hz
  unfold fluxResidual meanDS
  simp only [Function.comp_apply] at hz ⊢
  change _ = -fderiv ℝ (entropy γ) (rightMean h (U t) x)
    (deriv (rightMean h (flux γ ∘ U t) - flux γ ∘ rightMean h (U t)) x)
  rw [hr, map_sub, hz, sub_zero, ← map_neg, ← smul_neg, neg_sub]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem meanDS_bounds (hg : 1 < γ)
    (hK : closedBall p r ⊆ {u | Physical γ u}) :
    ∃ M : ℝ, 0 < M ∧ ∀ L h : ℝ, 0 < h → h < L → ∀ f, Integrable f (dx L) →
      (∀ᵐ x ∂dx L, f x ∈ closedBall p r) →
      ∀ᵐ x ∂dx (L-h), ‖meanDS γ h f x‖ ≤ M ∧
        ‖deriv (meanDS γ h f) x‖ ≤ M * ‖deriv (rightMean h f) x‖ := by
  let D := fderiv ℝ (entropy γ)
  have hc : ContDiffOn ℝ 1 D {u | Physical γ u} :=
    (entropy_smooth hg).fderiv_of_isOpen (physical_open hg) (by decide)
  have hd : ContDiffOn ℝ 0 (fderiv ℝ D) {u | Physical γ u} :=
    hc.fderiv_of_isOpen (physical_open hg) (by decide)
  obtain ⟨A,hA⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn
    (hc.continuousOn.mono hK)
  have hcmp : IsCompact ((fderiv ℝ D) '' closedBall p r) :=
    (isCompact_closedBall p r).image_of_continuousOn (hd.continuousOn.mono hK)
  have hbd : Bornology.IsBounded ((fderiv ℝ D) '' closedBall p r) := by
    apply IsCompact.isBounded
    exact hcmp
  obtain ⟨B,hB⟩ := hbd.exists_norm_le
  let M := max 1 (max A B)
  refine ⟨M, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro L h hh hl f hf hb
  filter_upwards [ae_restrict_mem measurableSet_Ioo, rightMean_hasDerivAt hh.le hl.le hf]
    with x hx hv
  have hmem := mean_range hh hl hf hb (show x ∈ uIcc 0 (L-h) from
    by rw [uIcc_of_le (sub_nonneg.mpr hl.le)]; exact Ioo_subset_Icc_self hx)
  have hdiff := (hc.contDiffAt ((physical_open hg).mem_nhds (hK hmem))).differentiableAt
    (by simp)
  refine ⟨(hA _ hmem).trans ((le_max_left A B).trans (le_max_right 1 _)), ?_⟩
  change ‖deriv (D ∘ rightMean h f) x‖ ≤ _
  rw [(hdiff.hasFDerivAt.comp_hasDerivAt x hv).deriv,hv.deriv]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((hB _ (mem_image_of_mem _ hmem)).trans
      ((le_max_right A B).trans (le_max_right 1 _))) (norm_nonneg _))

end Glass

