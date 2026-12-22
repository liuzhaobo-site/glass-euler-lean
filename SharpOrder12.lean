import CompactGain12
import SliceMass12
import EntropyDual12

open Set Filter MeasureTheory Real Glass.New12
open scoped ContDiff Topology

namespace Glass.EntropyLocal12
noncomputable section

/-- A smooth nondecreasing transition on [a, a + d], used with d > 0. -/
private def ramp (a d t : ℝ) := smoothTransition ((t - a) / d)

private theorem ramp_smooth (a d : ℝ) : ContDiff ℝ ∞ (ramp a d) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const d)

private theorem ramp_left {a d t : ℝ} (hd : 0 < d) (h : t ≤ a) : ramp a d t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le)

private theorem ramp_right {a d t : ℝ} (hd : 0 < d) (h : a + d ≤ t) : ramp a d t = 1 :=
  smoothTransition.one_of_one_le ((one_le_div hd).mpr (by linarith))

private theorem ramp_mono (a : ℝ) {d : ℝ} (hd : 0 < d) : Monotone (ramp a d) := by
  intro x y hxy
  exact smoothTransition.monotone (div_le_div_of_nonneg_right
    (sub_le_sub_right hxy a) hd.le)

private theorem ramp_deriv_left {a d t : ℝ} (hd : 0 < d) (h : t < a) :
    deriv (ramp a d) t = 0 := by
  have hc : ramp a d =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [gt_mem_nhds h] with x hx using ramp_left hd hx.le
  rw [hc.deriv_eq, deriv_const']

private theorem ramp_deriv_right {a d t : ℝ} (hd : 0 < d) (h : a + d < t) :
    deriv (ramp a d) t = 0 := by
  have hc : ramp a d =ᶠ[𝓝 t] (fun _ => 1) := by
    filter_upwards [lt_mem_nhds h] with x hx using ramp_right hd hx.le
  rw [hc.deriv_eq, deriv_const']

private theorem ramp_integral {a d T : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hb : a + d ≤ T) :
    (∫ t in Ioo 0 T, deriv (ramp a d) t) = 1 := by
  have hc := ramp_smooth a d
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : 0 ≤ T),
    intervalIntegral.integral_deriv_eq_sub' _ rfl
      (fun x _ => hc.differentiable (by simp) x) (hc.continuous_deriv (by simp)).continuousOn,
    ramp_left hd ha, ramp_right hd hb, sub_zero]

/-- A uniform bound on the distribution tested against smooth bumps also
bounds the endpoint difference, with the same constant. -/
theorem time_cost {B : ℝ} {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (hw : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo 0 T →
      (∀ t, 0 ≤ θ t) → (∀ t, θ t ≤ 1) → (∫ t in Ioo (0:ℝ) T, f t * deriv θ t) ≤ B) :
    f 0 ≤ f T + B := by
  by_contra! hfT
  obtain ⟨b, hb, hb'⟩ := exists_between (show f T < f 0 - B by linarith)
  obtain ⟨a, hba, ha⟩ := exists_between (show b + B < f 0 by linarith)
  obtain ⟨r, hr, h0⟩ := Metric.continuousWithinAt_iff.mp
    (hf 0 (left_mem_Icc.mpr hT.le)) (f 0 - a) (by linarith)
  obtain ⟨s, hs, h1⟩ := Metric.continuousWithinAt_iff.mp
    (hf T (right_mem_Icc.mpr hT.le)) (b - f T) (by linarith)
  obtain ⟨d, hd, hd'⟩ := exists_between (lt_min (lt_min hr hs) hT)
  let w := d / 5
  have hw' : 0 < w := by unfold w; linarith
  obtain ⟨⟨hdr,hds⟩,hdT⟩ := (and_congr_left' (lt_min_iff)).mp (lt_min_iff.mp hd')
  have hwT : 5*w < T := by unfold w; linarith
  let L := ramp w w
  let R := ramp (T-2*w) w
  have hL : ContDiff ℝ ∞ L := ramp_smooth _ _
  have hR : ContDiff ℝ ∞ R := ramp_smooth _ _
  have hsupp : Function.support (L-R) ⊆ Icc w (T-w) := by
    intro t ht
    change L t - R t ≠ 0 at ht
    constructor
    · by_contra! h
      exact ht (sub_eq_zero.mpr ((ramp_left hw' h.le).trans
        (ramp_left hw' (by linarith : t ≤ T-2*w)).symm))
    · by_contra! h
      exact ht (sub_eq_zero.mpr ((ramp_right hw' (by linarith : w+w ≤ t)).trans
        (ramp_right hw' (by linarith : T-2*w+w ≤ t)).symm))
  have hθ := hw (L-R) (hL.sub hR)
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)
    ((closure_minimal hsupp isClosed_Icc).trans (Icc_subset_Ioo hw' (by linarith)))
    (fun t => sub_nonneg.mpr (smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith : t-(T-2*w) ≤ t-w) hw'.le)))
    (fun t => sub_le_iff_le_add.mpr ((smoothTransition.le_one _).trans
      (le_add_of_nonneg_right (smoothTransition.nonneg _))))
  have hal : IntegrableOn (fun t => a * deriv L t) (Ioo 0 T) volume :=
    ((continuous_const.mul (hL.continuous_deriv (by simp))).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hbr : IntegrableOn (fun t => b * deriv R t) (Ioo 0 T) volume :=
    ((continuous_const.mul (hR.continuous_deriv (by simp))).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hint : IntegrableOn (fun t => f t * deriv (L-R) t) (Ioo 0 T) volume :=
    (hf.mul ((hL.sub hR).continuous_deriv (by simp)).continuousOn).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hle : (∫ t in Ioo 0 T, a * deriv L t - b * deriv R t) ≤ B := by
    refine le_trans (setIntegral_mono_on (hal.sub hbr) hint measurableSet_Ioo ?_) hθ
    intro t ht
    change a * deriv L t - b * deriv R t ≤ f t * deriv (L-R) t
    rw [deriv_sub (hL.differentiable (by simp) t) (hR.differentiable (by simp) t), mul_sub]
    apply sub_le_sub
    · by_cases h : t ≤ w+w
      · have hnear := h0 (Ioo_subset_Icc_self ht) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
          unfold w at h
          linarith)
        rw [Real.dist_eq, abs_lt] at hnear
        exact mul_le_mul_of_nonneg_right (by linarith) (ramp_mono w hw').deriv_nonneg
      · change a * deriv (ramp w w) t ≤ f t * deriv (ramp w w) t
        rw [ramp_deriv_right hw' (lt_of_not_ge h), mul_zero, mul_zero]
    · by_cases h : T-2*w ≤ t
      · have hnear := h1 (Ioo_subset_Icc_self ht) (by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
          unfold w at h
          linarith)
        rw [Real.dist_eq, abs_lt] at hnear
        exact mul_le_mul_of_nonneg_right (by linarith) (ramp_mono (T-2*w) hw').deriv_nonneg
      · change f t * deriv (ramp (T-2*w) w) t ≤ b * deriv (ramp (T-2*w) w) t
        rw [ramp_deriv_left hw' (lt_of_not_ge h), mul_zero, mul_zero]
  have hl : (∫ t in Ioo 0 T, deriv L t) = 1 := ramp_integral hw' hw'.le (by linarith)
  have hr' : (∫ t in Ioo 0 T, deriv R t) = 1 :=
    ramp_integral hw' (by linarith : 0 ≤ T-2*w) (by linarith)
  rw [integral_sub hal hbr, integral_const_mul, integral_const_mul, hl, hr'] at hle
  linarith


theorem space_cost {L B : ℝ} {f : ℝ → ℝ} (hf : Integrable f (dx L))
    (ht : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 L →
      (∀ x, 0 ≤ ψ x) → (∀ x, ψ x ≤ 1) → (∫ x, f x * ψ x ∂dx L) ≤ B) :
    (∫ x, f x ∂dx L) ≤ B := by
  let w := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have hw : Tendsto w atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.congr
    (fun n => one_div _)
  have hx (n) : 0 < w n := by unfold w; positivity
  have cut (n : ℕ) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioo 0 L ∧ (∀ x, ψ x ∈ Icc (0:ℝ) 1) ∧
      ∀ x ∈ Icc (w n) (L-w n), ψ x = 1 := by
    have hs : Icc (w n) (L-w n) ⊆ Ioo 0 L := Icc_subset_Ioo (hx n) (sub_lt_self _ (hx n))
    obtain ⟨V,ho,hv,hc⟩ := normal_exists_closure_subset isClosed_Icc isOpen_Ioo hs
    obtain ⟨ψ,hd,hr,hsp,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
      ho isClosed_Icc hv
    have hs' : tsupport ψ ⊆ Ioo 0 L := by rw [tsupport,hsp]; exact hc
    exact ⟨ψ,hd,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      (hs'.trans Ioo_subset_Icc_self),hs',fun x => hr (mem_range_self x),fun x => (he x).mp⟩
  choose ψ hd hc hs hb he using cut
  have lim : Tendsto (fun n => ∫ x, f x * ψ n x ∂dx L) atTop (𝓝 (∫ x, f x ∂dx L)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun n => hf.aestronglyMeasurable.mul (hd n).continuous.aestronglyMeasurable)
      hf.norm (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_mul,Real.norm_of_nonneg (hb n x).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb n x).2
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine (tendsto_const_nhds (x := f x)).congr' ?_
    filter_upwards [hw.eventually (gt_mem_nhds hx.1),
      hw.eventually (gt_mem_nhds (sub_pos.mpr hx.2))] with n h₁ h₂
    rw [he n x ⟨h₁.le,by linarith⟩,mul_one]
  exact le_of_tendsto lim (Eventually.of_forall fun n =>
    ht (ψ n) (hd n) (hc n) (hs n) (fun x => (hb n x).1) (fun x => (hb n x).2))

end
end Glass.EntropyLocal12

/-! Exact mass on open subrectangles via temporal transitions and spatial masks. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Glass.EntropyLocal12

variable {γ L T a b S R B : ℝ} {U : Path} {μ : Measure Plane}

private theorem tensor_deriv {ψ θ : ℝ → ℝ} (hp : ContDiff ℝ ∞ ψ)
    (ht : ContDiff ℝ ∞ θ) (z : ℝ × ℝ) :
    fderiv ℝ (fun w : ℝ × ℝ => θ w.1 * ψ w.2) z (1,0) = ψ z.2 * deriv θ z.1 := by
  have h₁ := (ht.differentiable (by simp) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h₂ := (hp.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
  have h := (h₁.mul h₂).fderiv
  change fderiv ℝ ((θ ∘ Prod.fst) * (ψ ∘ Prod.snd)) z (1,0) = _
  rw [h]
  simp

theorem endpoint_of_tests (hg : 1 < γ) (hT : 0 < T)
    (hu : Admissible γ L T U) (hc : TimeContinuous L T U)
    (bound : ∀ φ, IsTest L T φ → (∀ z, |φ z| ≤ 1) →
      derivTest L T (entField γ U) (1,0) φ ≤ B) :
    (∫ x, entropy γ (U T x)-entropy γ (U 0 x) ∂dx L) ≤ B := by
  have h₁ := entropy_integrable hg hu hc (left_mem_Icc.mpr hT.le)
  have h₂ := entropy_integrable hg hu hc (right_mem_Icc.mpr hT.le)
  refine space_cost (f := fun x => entropy γ (U T x) - entropy γ (U 0 x)) (h₂.sub h₁) ?_
  intro ψ hp hpc hps hpn hpb
  have hb : ∀ᵐ x ∂dx L, ‖ψ x‖ ≤ (1:ℝ) :=
    ae_of_all _ (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hpn x)]; exact hpb x)
  simp only [sub_mul]
  rw [integral_sub (h₂.mul_bdd hp.continuous.aestronglyMeasurable hb)
    (h₁.mul_bdd hp.continuous.aestronglyMeasurable hb)]
  suffices h : -(∫ x, entropy γ (U 0 x) * ψ x ∂dx L) ≤
      -(∫ x, entropy γ (U T x) * ψ x ∂dx L) + B by linarith only [h]
  refine time_cost hT (moment_continuous hg hu hc hp.continuous hpc).neg ?_
  intro θ ht htc hts htn htb
  let φ : Test := fun z => θ z.1 * ψ z.2
  have hs : tsupport φ ⊆ tsupport θ ×ˢ tsupport ψ := by
    apply closure_minimal _ ((isClosed_tsupport θ).prod (isClosed_tsupport ψ))
    intro z hz
    exact ⟨subset_closure (show θ z.1 ≠ 0 from left_ne_zero_of_mul hz),
      subset_closure (show ψ z.2 ≠ 0 from right_ne_zero_of_mul hz)⟩
  have hφ : IsTest L T φ :=
    ⟨(ht.comp contDiff_fst).mul (hp.comp contDiff_snd),
      (htc.prod hpc).of_isClosed_subset (isClosed_tsupport _) hs,
      hs.trans (Set.prod_mono hts hps)⟩
  have h := bound φ hφ (fun z => by
    change |θ z.1 * ψ z.2| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (htn _) (hpn _))]
    exact (mul_le_of_le_one_left (hpn _) (htb _)).trans (hpb _))
  have hw : Continuous (fun z : Plane => ψ z.2 * deriv θ z.1) :=
    (hp.continuous.comp continuous_snd).mul ((ht.continuous_deriv (by simp)).comp continuous_fst)
  have hi := strip_integrable hu (entropy_measurable γ) (entropy_smooth hg).continuousOn hw
  simp only [derivTest,entField,φ,tensor_deriv hp ht,← mul_assoc] at h
  simp only [← mul_assoc] at hi
  rw [Measure.volume_eq_prod,strip] at h hi
  rw [setIntegral_prod _ hi] at h
  simpa only [dx,integral_mul_const,Pi.neg_apply,neg_mul,integral_neg] using h

theorem entropy_rect_lower (hg : 1 < γ)
    (hu : Admissible γ L T U) (hc : TimeContinuous L T U)
    (hm : VariationMeasure L T (entField γ U) (1,0) μ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+S ≤ T) (hl : b+R ≤ L) (hS : 0 < S) :
    (∫ x in Ioo b (b+R), entropy γ (U (a+S) x)-entropy γ (U a x)) ≤
      (μ (cropRect a b S R)).toReal := by
  rw [← crop_entropy γ a b S R U]
  apply endpoint_of_tests hg hS (crop_admissible ha hb ht hl hu)
    (crop_timeContinuous ha hb ht hl hc)
  intro φ hp h₁
  obtain ⟨h₂,h₃,h₄⟩ := crop_test hp a b
  have hsub : cropRect a b S R ⊆ strip L T :=
    Set.prod_mono (Ioo_subset_Ioo ha ht) (Ioo_subset_Ioo hb hl)
  have h := hm.test (φ := cropTest a b φ) (isOpen_Ioo.prod isOpen_Ioo)
    ⟨⟨h₂,h₃,h₄.trans hsub⟩,h₄,fun _ => h₁ _⟩
  rw [derivTest_rect ha hb ht hl h₄,← crop_rect_integral] at h
  have he (z : ℝ × ℝ) : fderiv ℝ (cropTest a b φ) ((a,b)+z) = fderiv ℝ φ z := by
    unfold cropTest
    rw [fderiv_comp_add_right,add_comm (a,b) z,add_neg_cancel_right]
  simp only [he] at h
  exact (neg_le_abs _).trans h

theorem entropy_rect_mass (hg : 1 < γ)
    (hu : Admissible γ L T U) (hc : TimeContinuous L T U)
    (hm : VariationMeasure L T (entField γ U) (1,0) μ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+S ≤ T) (hl : b+R ≤ L) (hS : 0 < S) (hR : 0 < R) :
    μ (cropRect a b S R) = ENNReal.ofReal
      (∫ x in Ioo b (b+R), entropy γ (U (a+S) x)-entropy γ (U a x)) := by
  have bound : EntropyBound γ := fun {_ _ _} hL hT hu hc _ hφ hb =>
    entropy_derivative_bound hg hL hT hu hc hφ hb
  have : IsFiniteMeasure μ := hm.1
  exact le_antisymm (entropy_rect bound hu hc hm ha hb ht hl hS hR)
    ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr
      (entropy_rect_lower hg hu hc hm ha hb ht hl hS))

end Glass.EntropyLocal12
end

/-! From jump-by-jump measure order to the integral and rectangle
versions of (3.10), without calling the local gain theorem. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal
namespace Glass.EntropyLocal12
variable {γ L T ρ C D : ℝ} {U : Path} {p : State} {μ ν : Measure Plane}

theorem sharp_order (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ)
    (hC : 0 < C) (hD : 0 < D) (hu : Admissible γ L T U) (hb : Budget L T p ρ U)
    (hm : VariationMeasure L T (entField γ U) (1,0) μ)
    (hn : VariationMeasure L T (logP γ U) (0,1) ν)
    (hle : μ ≤ ENNReal.ofReal (C*ρ^2) • ν)
    (hP : ∀ t ∈ Icc 0 T, PressureEstimate γ L ρ D (U t)) :
    Sharp310 γ L T ρ C D U := by
  have : IsFiniteMeasure ν := hn.1
  have hC' : 0 ≤ C*ρ^2 := by positivity
  have htv := uniform_time hρ hD hP
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top htv
  have hmass := slice_mass hL hT hρ hD hu hb.1 hn hP
  obtain ⟨hi,he⟩ := pressureTVAt_integral hu hb.1 hfin
  have hor (s : Set Plane) : (μ s).toReal ≤ C*ρ^2*(ν s).toReal := by
    have h : μ s ≤ ENNReal.ofReal (C*ρ^2) * ν s := hle s
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC'] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)) h
  have hrect (a b S R : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ b) (ht : a+S ≤ T) (hl : b+R ≤ L)
      (hS : 0 < S) (_hR : 0 < R) :
      (∫ x in Ioo b (b+R), entropy γ (U (a+S) x)-entropy γ (U a x)) ∈
        Icc 0 (C*ρ^2*(ν (cropRect a b S R)).toReal) := by
    refine ⟨?_, (entropy_rect_lower hg hu hb.1 hm ha hx ht hl hS).trans (hor _)⟩
    rw [← crop_entropy γ a b S R U]
    apply integral_nonneg_of_ae
    filter_upwards [entropy_monotone hg hS (crop_admissible ha hx ht hl hu)
      (crop_timeContinuous ha hx ht hl hb.1) (left_mem_Icc.mpr hS.le)
      (right_mem_Icc.mpr hS.le) hS.le] with x h using sub_nonneg.mpr h
  unfold Sharp310
  rw [he]
  refine ⟨μ,ν,hm,hn,fun _ hp => entropy_rep hg hu hm hp,hle,hmass.trans htv,hi,?_,?_,hrect⟩
  · have h := hrect 0 0 T L le_rfl le_rfl (by simp) (by simp) hT hL
    have hv : (ν (cropRect 0 0 T L)).toReal ≤ (totalVariation γ L T U).toReal :=
      ENNReal.toReal_mono hfin ((measure_mono (subset_univ _)).trans hmass)
    simpa only [dx,zero_add] using
      (Icc_subset_Icc le_rfl (mul_le_mul_of_nonneg_left hv hC') h)
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top htv
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    exact (mul_le_mul_of_nonneg_left h hC').trans_eq (by ring)

end Glass.EntropyLocal12

