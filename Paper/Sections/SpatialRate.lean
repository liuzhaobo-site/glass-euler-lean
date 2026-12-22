import Paper.Sections.MeanLaw
import Paper.Sections.ChainSpace
import Paper.Sections.MeanStrip

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff
namespace Glass

variable {γ L T h r ρ C D M A : ℝ} {U : Path} {p : State}

private theorem weighted_bound {B : ℝ → State →L[ℝ] ℝ} {R V : Profile}
    {ψ : ℝ → ℝ} (hL : 0 ≤ L) (hM : 0 < M) (hA : 0 ≤ A) (hC : 0 < C)
    (hac : AbsolutelyContinuousOnInterval B 0 L)
    (hr : AbsolutelyContinuousOnInterval R 0 L)
    (hp : ContDiff ℝ 1 ψ) (hs : tsupport ψ ⊆ Ioo 0 L)
    (hw : ∀ x, ψ x ∈ Icc (0:ℝ) 1) (hd : ∀ x, ‖deriv ψ x‖ ≤ A)
    (hb : ∀ᵐ x ∂dx L, ‖B x‖ ≤ M ∧ ‖deriv B x‖ ≤ M * ‖deriv V x‖)
    (hq : ∀ x ∈ Ioo 0 L, ‖R x‖ ≤ C * ρ^2)
    (hi : Integrable R (dx L)) (he : (∫ x, ‖R x‖ ∂dx L) ≤ D*h*ρ)
    (hv : Integrable (deriv V) (dx L)) (ht : (∫ x, ‖deriv V x‖ ∂dx L) ≤ ρ) :
    -(∫ x, ψ x * B x (deriv R x) ∂dx L) ≤ A*M*(D*h*ρ) + M*C*ρ^3 := by
  obtain ⟨_,hi',eq⟩ := ac_space_weighted hL hac hr hp hs
  rw [eq, neg_neg]
  have h₁ := hi.norm.const_mul (A*M)
  have h₂ := hv.norm.const_mul (M*(C*ρ^2))
  refine le_trans (integral_mono_ae hi' (h₁.add h₂) ?_) ?_
  · filter_upwards [hb,ae_restrict_mem measurableSet_Ioo] with x hx hx'
    simp only [Pi.add_apply]
    apply add_le_add
    · apply (le_abs_self _).trans
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hd x) (((B x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hx.1 (norm_nonneg _))) (abs_nonneg _) hA
    · apply (le_abs_self _).trans
      rw [abs_mul, abs_of_nonneg (hw x).1]
      apply (mul_le_of_le_one_left (abs_nonneg _) (hw x).2).trans
      apply ((deriv B x).le_opNorm _).trans
      exact (mul_le_mul hx.2 (hq x hx') (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
  · simp only [Pi.add_apply]
    rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
      ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ M*(C*ρ^2))).trans_eq (by ring))

theorem mean_entropy_spatial (hg : 1 < γ) (hp : Physical γ p) :
    ∃ r C D : ℝ, 0 < r ∧ 0 < C ∧ 0 < D ∧
    ∀ L T ρ h : ℝ, 0 < T → 0 < ρ → ρ ≤ r → 0 < h → h < L →
    ∀ U, Admissible γ L T U → Budget L T p ρ U →
    ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → tsupport ψ ⊆ Ioo 0 (L-h) →
    (∀ x, ψ x ∈ Icc (0:ℝ) 1) → ∀ A : ℝ, 0 ≤ A → (∀ x, ‖deriv ψ x‖ ≤ A) →
      (∫ x, ψ x * (entropy γ (rightMean h (U T) x) -
        entropy γ (rightMean h (U 0) x)) ∂dx (L-h)) ≤ T * (A*D*h*ρ + C*ρ^3) := by
  obtain ⟨r,hr,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds hp)
  obtain ⟨M,hM,ds⟩ := meanDS_bounds hg hK
  obtain ⟨r₁,C,hr₁,hC,quad⟩ := residual_quadratic hg hp
  obtain ⟨r₂,D,hr₂,hD,small⟩ := residual_l1 hg hp
  refine ⟨min r (min r₁ r₂),M*C,M*D,by positivity,by positivity,by positivity,?_⟩
  intro L T ρ h hT hρ hρr hh hl U hu hb ψ hψ hs hw A hA hd
  have h₁ := (le_min_iff.mp (le_min_iff.mp hρr).2).1
  have h₂ := (le_min_iff.mp (le_min_iff.mp hρr).2).2
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᵐ x ∂dx L, U t x ∈ closedBall p r := by
    filter_upwards [near_ae hρ.le (hb.2 t ht)] with x hx
    rw [mem_closedBall,dist_eq_norm]
    exact hx.trans (le_min_iff.mp hρr).1
  have hv' (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Ioo 0 (L-h)) :
      rightMean h (U t) x ∈ closedBall p r := by
    apply mean_range hh hl (hb.2 t ht).1 (hv t ht)
    rw [uIcc_of_le (sub_nonneg.mpr hl.le)]
    exact Ioo_subset_Icc_self hx
  obtain ⟨he,hi⟩ := mean_entropy_time hg hT hh hl hu hb.1 (isCompact_closedBall p r)
    hK hv' hψ.continuous (mean_evolution hg (hh.trans hl) hT hh hu hb.1)
  rw [he]
  have : IsFiniteMeasure (dx T) := by unfold dx; infer_instance
  refine le_trans (integral_mono_ae hi (integrable_const
    (A * (M * D) * h * ρ + M * C * ρ^3)) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' := Ioo_subset_Icc_self ht
    have hn := hb.2 t ht'
    have htv := (le_add_left le_rfl).trans hn.2
    obtain ⟨ha,hr'⟩ := mean_ac_pair hg hh hl hK hn.1 (hv t ht')
    obtain ⟨hj,he'⟩ := small L ρ h hρ h₂ hh hl _ hn
    have est := weighted_bound (sub_nonneg.mpr hl.le) hM hA hC ha hr'
      hψ hs hw hd (ds L h hh hl _ hn.1 (hv t ht'))
      (fun x hx => (quad L ρ h hρ.le h₁ hh _ hn x hx).2) hj he'
      (rightMean_deriv_integrable hh.le hl.le hn.1) (rightMean_deriv_bound hh hl hρ htv)
    refine le_trans (le_of_eq ?_) (est.trans_eq (by ring))
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [mean_cancellation hg hh hl hK t hn.1 (hv t ht')] with x hx
    exact (congrArg (ψ x * ·) hx).trans (mul_neg _ _)
  · rw [integral_const, smul_eq_mul, measureReal_def, dx, Measure.restrict_apply_univ,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT.le]

end Glass

