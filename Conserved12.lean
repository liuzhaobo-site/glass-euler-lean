import Paper.Sections.TimeLip
import Paper.Sections.ResidualLimit
import Paper.Sections.MeanStrip
import Paper.Sections.MeanTrace

/-! Averages of weak solutions. The derivations in Paper.Sections
are specialized here to conservation, measurability, compact range and
time continuity alone. No entropy inequality enters any hypothesis. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace Glass.JumpSign12

variable {γ L T ρ : ℝ} {p : State} {U : Path}

def Conservation (γ L T : ℝ) (U : Path) : Prop :=
  ∀ i : Fin 3, ∀ φ : Test, IsTest L T φ →
    weak L T U (fun u => u i) (fun u => flux γ u i) φ = 0

def Conserved (γ L T : ℝ) (U : Path) : Prop :=
  StripMeasurable L T U ∧
  (∃ K : Set State, IsCompact K ∧ K ⊆ {u | Physical γ u} ∧
    ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, U t x ∈ K) ∧ Conservation γ L T U

theorem conserved (hr : 0 < ρ) (hk : closedBall p ρ ⊆ {u | Physical γ u})
    (hb : Budget L T p ρ U) (hm : StripMeasurable L T U) (hw : Conservation γ L T U) :
    Conserved γ L T U := by
  refine ⟨hm, ⟨_,isCompact_closedBall p ρ,hk,?_⟩,hw⟩
  intro t ht
  filter_upwards [near_ae hr.le (hb.2 t ht)] with x hx
  rwa [mem_closedBall,dist_eq_norm]

namespace Conserved

section
variable {γ L T : ℝ} {U : Path} {E : State → ℝ} {w : ℝ × ℝ → ℝ}

theorem slice_integrable (hu : Conserved γ L T U) (hc : TimeContinuous L T U)
    (hem : Measurable E) (he : ContinuousOn E {u | Physical γ u})
    {t : ℝ} (ht : t ∈ Icc 0 T) : Integrable (fun x => E (U t x)) (dx L) := by
  obtain ⟨K,hK,hp,hv⟩ := hu.2.1
  obtain ⟨A,ha⟩ := hK.exists_bound_of_continuousOn (he.mono hp)
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  refine (integrable_const A).mono'
    (hem.comp_aemeasurable (hc t ht).1.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hv t ht] with x hx using ha _ hx

/-- Continuity of weighted entropy on moving sections, from L¹ time continuity alone. -/
theorem weighted_continuous (hg : 1 < γ) (hu : Conserved γ L T U)
    (hc : TimeContinuous L T U) (hem : Measurable E)
    (he : ContDiffOn ℝ ∞ E {u | Physical γ u})
    (hw : Continuous w) (hb : ∀ z, ‖w z‖ ≤ 1) :
    ContinuousOn (fun t => ∫ x, E (U t x) * w (t,x) ∂dx L) (Icc 0 T) := by
  obtain ⟨K,hK,hp,hv⟩ := hu.2.1
  have hd : ContDiffOn ℝ 1 E {u | Physical γ u} := he.of_le (by decide)
  obtain ⟨C,hC⟩ := ((hd.locallyLipschitzOn (physical_convex hg)).mono
    hp).exists_lipschitzOnWith_of_compact hK
  have hm (t : ℝ) : AEStronglyMeasurable (fun x => w (t,x)) (dx L) :=
    (hw.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hI := fun {s : ℝ} (hs : s ∈ Icc 0 T) =>
    slice_integrable hu hc hem he.continuousOn hs
  have hi {s : ℝ} (hs : s ∈ Icc 0 T) (t : ℝ) :
      Integrable (fun x => E (U s x) * w (t,x)) (dx L) :=
    (hI hs).mul_bdd (hm t) (Eventually.of_forall fun x => hb (t,x))
  intro s hs
  have hfix : Tendsto (fun t => ∫ x, E (U s x) * w (t,x) ∂dx L)
      (𝓝[Icc 0 T] s) (𝓝 (∫ x, E (U s x) * w (s,x) ∂dx L)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖E (U s x)‖) _ _ (hI hs).norm
    · filter_upwards with x
      exact (continuous_const.mul (hw.comp
        (continuous_id.prodMk continuous_const))).continuousWithinAt
    · exact Eventually.of_forall fun t => (hi hs t).aestronglyMeasurable
    · filter_upwards with t
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
  have hdiff : Tendsto (fun t => (∫ x, E (U t x) * w (t,x) ∂dx L) -
      ∫ x, E (U s x) * w (t,x) ∂dx L) (𝓝[Icc 0 T] s) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun t => (C : ℝ) * l1 L (U t) (U s))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [← integral_sub (hi ht t) (hi hs t), l1, ← integral_const_mul]
      apply (norm_integral_le_integral_norm _).trans
      refine integral_mono_ae ((hi ht t).sub (hi hs t)).norm
        ((((hc t ht).1.sub (hc s hs).1).norm).const_mul _) ?_
      filter_upwards [hv t ht,hv s hs] with x hx hy
      change ‖E (U t x) * w (t,x) - E (U s x) * w (t,x)‖ ≤ _
      rw [← sub_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hb _)).trans (hC.norm_sub_le hx hy)
    · simpa only [mul_zero] using (hc s hs).2.const_mul (C : ℝ)
  simpa only [ContinuousWithinAt, sub_add_cancel, zero_add] using hdiff.add hfix
end

section
variable {γ L T : ℝ} {U : Path}

theorem strip_mem (hu : Conserved γ L T U) {K : Set State} (hK : MeasurableSet K)
    (h : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, U t x ∈ K) :
    ∀ᵐ z ∂volume.restrict (strip L T), U z.1 z.2 ∈ K := by
  let f : ℝ × ℝ → State := fun z => U z.1 z.2
  have hm := hu.1
  let g := hm.mk f
  have hgm : Measurable g := hm.stronglyMeasurable_mk.measurable
  have he : f =ᵐ[volume.restrict (strip L T)] g := hm.ae_eq_mk
  suffices hh : ∀ᵐ z ∂volume.restrict (strip L T), g z ∈ K by
    filter_upwards [he, hh] with z hz hz'
    change f z ∈ K
    rwa [hz]
  rw [Measure.volume_eq_prod, strip, ← Measure.prod_restrict] at he ⊢
  apply (Measure.ae_prod_iff_ae_ae (hgm hK)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioo, Measure.ae_ae_of_ae_prod he] with t ht ht'
  filter_upwards [ht', h t (Ioo_subset_Icc_self ht)] with x hx hx'
  rw [← hx]
  exact hx'

theorem strip_integrable (hu : Conserved γ L T U) {E : State → ℝ} {w : Test}
    (hem : Measurable E) (he : ContinuousOn E {u | Physical γ u}) (hw : Continuous w) :
    IntegrableOn (fun z => E (U z.1 z.2) * w z) (strip L T) := by
  obtain ⟨K, hK, hsub, hval⟩ := hu.2.1
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (he.mono hsub)
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := 0) (b := T)).prod
    (isCompact_Icc (a := 0) (b := L))).exists_bound_of_continuousOn hw.continuousOn
  have : IsFiniteMeasure (volume.restrict (strip L T)) := by
    rw [Measure.volume_eq_prod, strip, ← Measure.prod_restrict]
    infer_instance
  refine (integrable_const (A * B)).mono'
    (((hem.comp_aemeasurable hu.1.aemeasurable).mul hw.aemeasurable).aestronglyMeasurable) ?_
  filter_upwards [strip_mem hu hK.measurableSet hval,
    ae_restrict_mem (show MeasurableSet (strip L T) from
      measurableSet_Ioo.prod measurableSet_Ioo)] with z hz h'
  rw [norm_mul]
  exact mul_le_mul (hA _ hz) (hB _ ⟨Ioo_subset_Icc_self h'.1, Ioo_subset_Icc_self h'.2⟩)
    (norm_nonneg _) ((norm_nonneg _).trans (hA _ hz))
end

section
variable {γ L T : ℝ} {U : Path}

theorem spatial_moment_continuous (hg : 1 < γ) (hu : Conserved γ L T U)
    (hc : TimeContinuous L T U) {E : State → ℝ} (hem : Measurable E)
    (he : ContDiffOn ℝ ∞ E {u | Physical γ u}) {ψ : ℝ → ℝ}
    (hp : Continuous ψ) (hpc : HasCompactSupport ψ) :
    ContinuousOn (fun t => ∫ x, E (U t x) * ψ x ∂dx L) (Icc 0 T) := by
  obtain ⟨B,hB⟩ := hpc.exists_bound_of_continuous hp
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hD : 0 < B+1 := by positivity
  let w := fun z : ℝ × ℝ => ψ z.2 / (B+1)
  have hw : Continuous w := (hp.comp continuous_snd).div_const _
  have hb : ∀ z, ‖w z‖ ≤ 1 := by
    intro z
    rw [show w z = ψ z.2 / (B+1) from rfl, norm_div, Real.norm_of_nonneg hD.le,
      div_le_iff₀ hD, one_mul]
    exact (hB _).trans (le_add_of_nonneg_right zero_le_one)
  have h := (weighted_continuous hg hu hc hem he hw hb).mul
    (continuousOn_const (c := B+1))
  refine h.congr ?_
  intro t _
  change _ = (∫ x, E (U t x) * w (t,x) ∂dx L) * (B+1)
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  simp only [w, mul_assoc, div_mul_cancel₀ _ hD.ne']

private theorem euler_test_deriv {ψ θ : ℝ → ℝ} (hp : ContDiff ℝ ∞ ψ)
    (ht : ContDiff ℝ ∞ θ) (z : ℝ × ℝ) :
    fderiv ℝ (fun w : ℝ × ℝ => θ w.1 * ψ w.2) z (1,0) = ψ z.2 * deriv θ z.1 ∧
    fderiv ℝ (fun w : ℝ × ℝ => θ w.1 * ψ w.2) z (0,1) = deriv ψ z.2 * θ z.1 := by
  have h₁ := (ht.differentiable (by simp) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h₂ := (hp.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
  have h := (h₁.mul h₂).fderiv
  change fderiv ℝ ((θ ∘ Prod.fst) * (ψ ∘ Prod.snd)) z (1,0) = _ ∧
    fderiv ℝ ((θ ∘ Prod.fst) * (ψ ∘ Prod.snd)) z (0,1) = _
  rw [h]
  simp [mul_comm]

/-- Separate time and space in a tensor test of a conservation law. -/
theorem weak_moment (hg : 1 < γ) (hT : 0 < T)
    (hu : Conserved γ L T U) (hc : TimeContinuous L T U)
    (i : Fin 3) (ψ : ℝ → ℝ) (hp : ContDiff ℝ ∞ ψ) (hpc : HasCompactSupport ψ)
    (hps : tsupport ψ ⊆ Ioo 0 L) {s t : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    (∫ x, U t x i * ψ x ∂dx L) - (∫ x, U s x i * ψ x ∂dx L) =
      ∫ r in s..t, ∫ x, flux γ (U r x) i * deriv ψ x ∂dx L := by
  have hm : Measurable (fun u : State => u i) :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous.measurable
  have hd : ContDiffOn ℝ ∞ (fun u : State => u i) {u | Physical γ u} :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).contDiff.contDiffOn
  have hm' : Measurable (fun u : State => flux γ u i) := hm.comp (flux_measurable γ)
  have hd' : ContinuousOn (fun u : State => flux γ u i) {u | Physical γ u} :=
    ((contDiffOn_piLp _).mp (flux_smooth γ) i).continuousOn
  have hdψ := hp.continuous_deriv (by simp)
  refine weak_time_increment hT (spatial_moment_continuous hg hu hc hm hd hp.continuous hpc)
    (B := fun r => ∫ x, flux γ (U r x) i * deriv ψ x ∂dx L) ?_ ?_ hs ht hst
  · have hi := strip_integrable hu hm' hd' (hdψ.comp continuous_snd)
    rw [IntegrableOn, Measure.volume_eq_prod, strip, ← Measure.prod_restrict] at hi
    exact hi.integral_prod_left
  intro θ hθ hθc hθs
  let φ : Test := fun z => θ z.1 * ψ z.2
  have hsφ : tsupport φ ⊆ tsupport θ ×ˢ tsupport ψ := by
    apply closure_minimal _ ((isClosed_tsupport θ).prod (isClosed_tsupport ψ))
    intro z hz
    exact ⟨subset_closure (show θ z.1 ≠ 0 from left_ne_zero_of_mul hz),
      subset_closure (show ψ z.2 ≠ 0 from right_ne_zero_of_mul hz)⟩
  have hφ : IsTest L T φ :=
    ⟨(hθ.comp contDiff_fst).mul (hp.comp contDiff_snd),
      (hθc.prod hpc).of_isClosed_subset (isClosed_tsupport _) hsφ,
      hsφ.trans (Set.prod_mono hθs hps)⟩
  have hw := hu.2.2 i φ hφ
  have hi : IntegrableOn (fun z => U z.1 z.2 i * (ψ z.2 * deriv θ z.1)) (strip L T) :=
    strip_integrable hu hm hd.continuousOn
      ((hp.continuous.comp continuous_snd).mul ((hθ.continuous_deriv (by simp)).comp continuous_fst))
  have hi' : IntegrableOn (fun z => flux γ (U z.1 z.2) i * (deriv ψ z.2 * θ z.1)) (strip L T) :=
    strip_integrable hu hm' hd' ((hdψ.comp continuous_snd).mul (hθ.continuous.comp continuous_fst))
  simp only [weak, φ, fun z => (euler_test_deriv hp hθ z).1,
    fun z => (euler_test_deriv hp hθ z).2] at hw
  rw [integral_add hi hi'] at hw
  rw [Measure.volume_eq_prod, strip] at hw hi hi'
  rw [setIntegral_prod _ hi, setIntegral_prod _ hi'] at hw
  simpa only [dx, ← mul_assoc, integral_mul_const] using hw
end

section
variable {γ L T s t : ℝ} {U : Path}

private theorem integrable_substrip {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × ℝ → E} (h : IntegrableOn f (strip L T)) (hs : 0 ≤ s) (ht : t ≤ T) :
    Integrable f ((volume.restrict (Ioc s t)).prod (dx L)) := by
  have h' : IntegrableOn f (Ioo s t ×ˢ Ioo 0 L) :=
    h.mono_set (Set.prod_mono (Ioo_subset_Ioo hs ht) (Subset.refl _))
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    restrict_Ioo_eq_restrict_Ioc (a := s)] at h'
  exact h'

theorem flux_strip_integrable (hu : Conserved γ L T U) :
    IntegrableOn (fun z => flux γ (U z.1 z.2)) (strip L T) := by
  obtain ⟨K,hK,hsub,hval⟩ := hu.2.1
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn ((flux_smooth γ).continuousOn.mono hsub)
  have : IsFiniteMeasure (volume.restrict (strip L T)) := by
    rw [Measure.volume_eq_prod, strip, ← Measure.prod_restrict]
    infer_instance
  refine (integrable_const A).mono'
    (((flux_measurable γ).comp_aemeasurable hu.1.aemeasurable).aestronglyMeasurable) ?_
  filter_upwards [strip_mem hu hK.measurableSet hval] with z hz
  exact hA _ hz

/-- The same full-measure set of spatial points works for all time subintervals. -/
theorem flux_intervalIntegrable_ae (hu : Conserved γ L T U) (hT : 0 ≤ T) :
    ∀ᵐ x ∂dx L, IntervalIntegrable (fun r => flux γ (U r x)) volume 0 T := by
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have hi := integrable_substrip (flux_strip_integrable hu) le_rfl le_rfl
  filter_upwards [hi.prod_left_ae] with x hx
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hx

theorem fluxTime_integrable (hu : Conserved γ L T U)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    Integrable (fluxTime γ U s t) (dx L) := by
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  unfold fluxTime
  simp only [intervalIntegral.integral_of_le hst]
  exact (integrable_substrip (flux_strip_integrable hu) hs.1 ht.2).integral_prod_right

/-- Fubini for the flux term of a weak spatial moment. -/
theorem fluxTime_swap (hu : Conserved γ L T U) (i : Fin 3)
    (ψ : ℝ → ℝ) (hp : ContDiff ℝ ∞ ψ)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    (∫ r in s..t, ∫ x, flux γ (U r x) i * deriv ψ x ∂dx L) =
      ∫ x, fluxTime γ U s t x i * deriv ψ x ∂dx L := by
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have hm : Measurable (fun u : State => flux γ u i) :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous.measurable.comp (flux_measurable γ)
  have hd : ContinuousOn (fun u : State => flux γ u i) {u | Physical γ u} :=
    ((contDiffOn_piLp _).mp (flux_smooth γ) i).continuousOn
  have hw := strip_integrable hu hm hd ((hp.continuous_deriv (by simp)).comp continuous_snd)
  have hi := integrable_substrip (flux_strip_integrable hu) hs.1 ht.2
  rw [intervalIntegral.integral_of_le hst]
  refine (integral_integral_swap (f := fun r x => flux γ (U r x) i * deriv ψ x)
    (integrable_substrip hw hs.1 ht.2)).trans ?_
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with x hx
  rw [integral_mul_const, fluxTime, intervalIntegral.integral_of_le hst]
  exact congrArg (fun y => y * deriv ψ x)
    ((EuclideanSpace.proj i : State →L[ℝ] ℝ).integral_comp_comm hx)
end

section
variable {L T γ h : ℝ} {U : Path}

theorem mean_increment (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hh : 0 < h)
    (hu : Conserved γ L T U) (hc : TimeContinuous L T U)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    ∀ᵐ x ∂dx (L-h), rightMean h (U t) x - rightMean h (U s) x =
      h⁻¹ • (fluxTime γ U s t x - fluxTime γ U s t (x+h)) := by
  let F : Profile := fun x => U t x - U s x
  let G := fluxTime γ U s t
  have hF : Integrable F (dx L) := (hc t ht).1.sub (hc s hs).1
  have hG : Integrable G (dx L) := fluxTime_integrable hu hs ht hst
  have he (i : Fin 3) : ∀ᵐ x ∂dx (L-h),
      (∫ y in x..x+h, F y i) = G x i - G (x+h) i := by
    let A := (EuclideanSpace.proj i : State →L[ℝ] ℝ)
    apply primitive_increment hL hh (A.integrable_comp hF) (A.integrable_comp hG)
    intro ψ hp hpc hps
    obtain ⟨B,hB⟩ := hpc.exists_bound_of_continuous hp.continuous
    have hb : ∀ᵐ x ∂dx L, ‖ψ x‖ ≤ B := Eventually.of_forall hB
    have hh' (r : ℝ) (hr : r ∈ Icc 0 T) :
        Integrable (fun x => U r x i * ψ x) (dx L) :=
      (A.integrable_comp (hc r hr).1).mul_bdd hp.continuous.aestronglyMeasurable hb
    change (∫ x, (U t x i - U s x i) * ψ x ∂dx L) = _
    simp_rw [sub_mul]
    rw [integral_sub (hh' t ht) (hh' s hs)]
    exact (weak_moment hg hT hu hc i ψ hp hpc hps hs ht hst).trans
      (fluxTime_swap hu i ψ hp hs ht hst)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_all_iff.mpr he] with x hx hx'
  have hi (r : ℝ) (hr : r ∈ Icc 0 T) : IntervalIntegrable (U r) volume x (x+h) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_add_of_nonneg_right hh.le)).mpr
      (IntegrableOn.mono_set (show IntegrableOn (U r) (Ioo 0 L) volume from (hc r hr).1)
        (Ioo_subset_Ioo hx.1.le (lt_sub_iff_add_lt.mp hx.2).le))
  rw [rightMean_interval hh.le, rightMean_interval hh.le, ← smul_sub,
    ← intervalIntegral.integral_sub (hi t ht) (hi s hs)]
  congr 1
  ext i
  have hFi : IntervalIntegrable F volume x (x+h) := (hi t ht).sub (hi s hs)
  exact ((EuclideanSpace.proj i : State →L[ℝ] ℝ).intervalIntegral_comp_comm hFi).symm.trans
    (hx' i)
end

section
variable {γ L T h : ℝ} {U : Path}

theorem meanSlope_strip_integrable (hh : 0 ≤ h) (hu : Conserved γ L T U) :
    IntegrableOn (fun z => meanSlope γ h U z.1 z.2) (strip (L-h) T) := by
  have hi := flux_strip_integrable hu
  have hsub : strip (L-h) T ⊆ strip L T :=
    Set.prod_mono (Subset.refl _) (Ioo_subset_Ioo le_rfl (sub_le_self L hh))
  have hm : MapsTo (Prod.map id (fun x : ℝ => x+h)) (strip (L-h) T) (strip L T) := by
    intro z hz
    exact ⟨hz.1, add_pos_of_pos_of_nonneg hz.2.1 hh, lt_sub_iff_add_lt.mp hz.2.2⟩
  have hpres : MeasurePreserving (Prod.map id (fun x : ℝ => x+h))
      (volume : Measure (ℝ × ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (measurePreserving_add_right volume h)
  have hp := hpres.restrict_preimage
    (show MeasurableSet (strip L T) from measurableSet_Ioo.prod measurableSet_Ioo)
  have hs : IntegrableOn (fun z => flux γ (U z.1 (z.2+h))) (strip (L-h) T) := by
    exact IntegrableOn.mono_set (hp.integrable_comp_of_integrable hi) hm.subset_preimage
  exact ((hi.mono_set hsub).sub hs).smul h⁻¹

/-- The time primitive of the slope is the difference of the integrated fluxes
at both ends of the averaging interval, simultaneously for all times. -/
theorem meanSlope_primitive (hT : 0 ≤ T) (hh : 0 ≤ h) (hu : Conserved γ L T U) :
    ∀ᵐ x ∂dx (L-h), IntervalIntegrable (fun r => meanSlope γ h U r x) volume 0 T ∧
      ∀ t ∈ Icc 0 T, (∫ r in (0:ℝ)..t, meanSlope γ h U r x) =
        h⁻¹ • (fluxTime γ U 0 t x - fluxTime γ U 0 t (x+h)) := by
  have hf := flux_intervalIntegrable_ae hu hT
  have hm : MapsTo (fun x => x+h) (Ioo 0 (L-h)) (Ioo 0 L) :=
    fun _ hx => ⟨add_pos_of_pos_of_nonneg hx.1 hh, lt_sub_iff_add_lt.mp hx.2⟩
  have hf₁ := hf.filter_mono (ae_mono (Measure.restrict_mono
    (Ioo_subset_Ioo le_rfl (sub_le_self L hh)) le_rfl))
  have hf₂ := ((measurePreserving_add_right volume h).quasiMeasurePreserving.restrict hm).ae hf
  filter_upwards [hf₁,hf₂] with x hx hy
  refine ⟨(hx.sub hy).smul h⁻¹, fun t ht => ?_⟩
  have hsub := uIcc_subset_uIcc_left (show t ∈ uIcc 0 T from (uIcc_of_le hT).symm ▸ ht)
  rw [show (fun r => meanSlope γ h U r x) =
    (fun r => h⁻¹ • (flux γ (U r x) - flux γ (U r (x+h)))) from rfl,
    intervalIntegral.integral_smul, intervalIntegral.integral_sub
      (hx.mono_set hsub) (hy.mono_set hsub)]
  rfl

theorem mean_time_ac (hT : 0 < T) (hh : 0 < h)
    (hu : Conserved γ L T U) (hc : TimeContinuous L T U)
    (he : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx (L-h),
      rightMean h (U t) x - rightMean h (U 0) x =
        h⁻¹ • (fluxTime γ U 0 t x - fluxTime γ U 0 t (x+h))) :
    ∀ᵐ x ∂dx (L-h), AbsolutelyContinuousOnInterval (fun t => rightMean h (U t) x) 0 T ∧
      ∀ᵐ t ∂dx T, HasDerivAt (fun r => rightMean h (U r) x) (meanSlope γ h U t x) t := by
  let F := fun t x => rightMean h (U t) x - rightMean h (U 0) x
  let G := fun t x => ∫ r in (0:ℝ)..t, meanSlope γ h U r x
  have hp := meanSlope_primitive hT.le hh.le hu
  have hF : ∀ᵐ x ∂dx (L-h), ContinuousOn (fun t => F t x) (Icc 0 T) := by
    unfold dx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (rightMean_time_continuous hh hx hc).sub continuousOn_const
  have hsub {t : ℝ} (ht : t ∈ Icc 0 T) : uIcc 0 t ⊆ uIcc 0 T :=
    uIcc_subset_uIcc_left ((uIcc_of_le hT.le).symm ▸ ht)
  have hG : ∀ᵐ x ∂dx (L-h), ContinuousOn (fun t => G t x) (Icc 0 T) := by
    filter_upwards [hp] with x hx
    have hga : AbsolutelyContinuousOnInterval (fun t => G t x) 0 T :=
      ac_of_integral_sub_eq hT.le hx.1 (fun s hs t ht =>
        intervalIntegral.integral_interval_sub_left (hx.1.mono_set (hsub ht))
          (hx.1.mono_set (hsub hs)))
    simpa only [uIcc_of_le hT.le] using hga.continuousOn
  have hFG : ∀ᵐ x ∂dx (L-h), ∀ t ∈ Icc 0 T, F t x = G t x := by
    apply ae_all_time_eq hF hG
    intro t ht
    filter_upwards [he t ht,hp] with x hx hx' using hx.trans (hx'.2 t ht).symm
  filter_upwards [hFG,hp] with x hx hx'
  have hinc (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      rightMean h (U t) x - rightMean h (U s) x = ∫ r in s..t, meanSlope γ h U r x := by
    rw [← intervalIntegral.integral_interval_sub_left (hx'.1.mono_set (hsub ht))
      (hx'.1.mono_set (hsub hs))]
    change _ = G t x - G s x
    rw [← hx t ht, ← hx s hs]
    exact (sub_sub_sub_cancel_right _ _ _).symm
  exact ⟨ac_of_integral_sub_eq hT.le hx'.1 hinc, ae_deriv_of_integral_sub_eq hT.le hx'.1 hinc⟩
end

section
variable {γ L T h r : ℝ} {U : Path} {p : State} {f : Profile}

theorem mean_evolution (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hh : 0 < h)
    (hu : Conserved γ L T U) (hc : TimeContinuous L T U) :
    ∀ᵐ x ∂dx (L-h), AbsolutelyContinuousOnInterval (fun t => rightMean h (U t) x) 0 T ∧
      ∀ᵐ t ∂dx T, HasDerivAt (fun r => rightMean h (U r) x) (meanSlope γ h U t x) t :=
  mean_time_ac hT hh hu hc (fun _ ht =>
    mean_increment hg hL hT hh hu hc (left_mem_Icc.mpr hT.le) ht ht.1)
end

section
variable {γ L T ρ h C s t : ℝ} {U : Path}

theorem mean_lip (hg : 1 < γ) (hT : 0 < T) (hh : 0 < h) (hl : h < L)
    (hu : Conserved γ L T U) (hc : TimeContinuous L T U)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t)
    (hb : ∀ r ∈ Icc 0 T, (∫ x, ‖meanSlope γ h U r x‖ ∂dx (L-h)) ≤ C*ρ) :
    (∫ x, ‖rightMean h (U t) x - rightMean h (U s) x‖ ∂dx (L-h)) ≤ C*ρ*(t-s) := by
  have : IsFiniteMeasure (dx (L-h)) := by unfold dx; infer_instance
  have hi : IntegrableOn (fun z => ‖meanSlope γ h U z.1 z.2‖)
      (Ioo s t ×ˢ Ioo 0 (L-h)) :=
    IntegrableOn.mono_set (meanSlope_strip_integrable hh.le hu).norm
      (Set.prod_mono (Ioo_subset_Ioo hs.1 ht.2) (Subset.refl _))
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  have hsub {r : ℝ} (hr : r ∈ Icc 0 T) : uIcc 0 r ⊆ uIcc 0 T :=
    uIcc_subset_uIcc_left ((uIcc_of_le hT.le).symm ▸ hr)
  have hinc : ∀ᵐ x ∂dx (L-h), rightMean h (U t) x - rightMean h (U s) x =
      ∫ r in Ioo s t, meanSlope γ h U r x := by
    have h₀ := left_mem_Icc.mpr hT.le
    filter_upwards [mean_increment hg (hh.trans hl) hT hh hu hc h₀ ht ht.1,
      mean_increment hg (hh.trans hl) hT hh hu hc h₀ hs hs.1,
      meanSlope_primitive hT.le hh.le hu] with x hxt hxs hx
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst,
      ← intervalIntegral.integral_interval_sub_left (hx.1.mono_set (hsub ht))
        (hx.1.mono_set (hsub hs)), hx.2 t ht, hx.2 s hs, ← hxt, ← hxs,
      sub_sub_sub_cancel_right]
  have hmean : Integrable (fun x => ‖rightMean h (U t) x - rightMean h (U s) x‖)
      (dx (L-h)) :=
    ((rightMean_integrable h (hc t ht).1).sub (rightMean_integrable h (hc s hs).1)).norm
  calc
    _ ≤ ∫ x, (∫ r in Ioo s t, ‖meanSlope γ h U r x‖) ∂dx (L-h) := by
      apply integral_mono_ae hmean hi.integral_prod_right
      filter_upwards [hinc] with x hx
      rw [hx]
      exact norm_integral_le_integral_norm _
    _ = ∫ r in Ioo s t, ∫ x, ‖meanSlope γ h U r x‖ ∂dx (L-h) :=
      (integral_integral_swap hi).symm
    _ ≤ ∫ _ in Ioo s t, C*ρ :=
      setIntegral_mono_on hi.integral_prod_left (integrable_const _) measurableSet_Ioo
        (fun r hr => hb r (Ioo_subset_Icc_self (Ioo_subset_Ioo hs.1 ht.2 hr)))
    _ = _ := by
      rw [setIntegral_const, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hst), smul_eq_mul, mul_comm]

/-- Both endpoint averaging errors contribute at most hρ/2 each. -/
theorem profile_lip_interior (hg : 1 < γ) (hT : 0 < T) (hh : 0 < h) (hl : h < L)
    (hu : Conserved γ L T U) (hc : TimeContinuous L T U)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t)
    (hb : ∀ r ∈ Icc 0 T, (∫ x, ‖meanSlope γ h U r x‖ ∂dx (L-h)) ≤ C*ρ)
    (hr : 0 < ρ) (hvt : tv L (U t) ≤ ENNReal.ofReal ρ)
    (hvs : tv L (U s) ≤ ENNReal.ofReal ρ) :
    (∫ x, ‖U t x - U s x‖ ∂dx (L-h)) ≤ C*ρ*(t-s) + h*ρ := by
  have hu' {r : ℝ} (hr : r ∈ Icc 0 T) : Integrable (U r) (dx (L-h)) :=
    IntegrableOn.mono_set (hc r hr).1 (Ioo_subset_Ioo le_rfl (sub_le_self L hh.le))
  have hv {r : ℝ} (hr : r ∈ Icc 0 T) : Integrable (rightMean h (U r)) (dx (L-h)) :=
    rightMean_integrable h (hc r hr).1
  have herr {r : ℝ} (hr : r ∈ Icc 0 T) :
      Integrable (fun x => ‖rightMean h (U r) x - U r x‖) (dx (L-h)) :=
    ((hv hr).sub (hu' hr)).norm
  have hmean : Integrable (fun x => ‖rightMean h (U t) x - rightMean h (U s) x‖)
      (dx (L-h)) := ((hv ht).sub (hv hs)).norm
  have htri (x : ℝ) : ‖U t x - U s x‖ ≤ ‖rightMean h (U t) x - U t x‖ +
      ‖rightMean h (U t) x - rightMean h (U s) x‖ + ‖rightMean h (U s) x - U s x‖ := by
    simp only [← dist_eq_norm]
    rw [dist_comm (rightMean h (U t) x) (U t x)]
    exact dist_triangle4 _ _ _ _
  have hi : Integrable (fun x => ‖U t x - U s x‖) (dx (L-h)) := ((hu' ht).sub (hu' hs)).norm
  refine le_trans (integral_mono hi (((herr ht).add hmean).add (herr hs)) htri) ?_
  simp only [Pi.add_apply]
  have hsum : Integrable (fun x => ‖rightMean h (U t) x - U t x‖ +
      ‖rightMean h (U t) x - rightMean h (U s) x‖) (dx (L-h)) := (herr ht).add hmean
  rw [integral_add hsum (herr hs), integral_add (herr ht) hmean]
  have hm := mean_lip hg hT hh hl hu hc hs ht hst hb
  have h₁ := rightMean_translation hh hl hr hvt
  have h₂ := rightMean_translation hh hl hr hvs
  exact (add_le_add (add_le_add h₁ hm) h₂).trans_eq (by ring)
end

section
variable {γ L T h : ℝ} {U : Path}

theorem meanStrip_integrable (hg : 1 < γ) (_hT : 0 < T)
    (hh : 0 < h) (hl : h < L) (hu : Conserved γ L T U) (hc : TimeContinuous L T U)
    {K : Set State} (hK : IsCompact K) (hphys : K ⊆ {u | Physical γ u})
    (hval : ∀ t ∈ Icc 0 T, ∀ x ∈ Ioo 0 (L-h), rightMean h (U t) x ∈ K)
    {ψ : ℝ → ℝ} (hp : Continuous ψ) :
    IntegrableOn (fun z => ψ z.2 * fderiv ℝ (entropy γ) (rightMean h (U z.1) z.2)
      (meanSlope γ h U z.1 z.2)) (strip (L-h) T) := by
  let A := fun z : ℝ × ℝ => fderiv ℝ (entropy γ) (rightMean h (U z.1) z.2)
  have hs : MeasurableSet (strip (L-h) T) := measurableSet_Ioo.prod measurableSet_Ioo
  have hm : MapsTo (fun z => rightMean h (U z.1) z.2) (strip (L-h) T) K :=
    fun z hz => hval z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2
  have hd : ContDiffOn ℝ 1 (fderiv ℝ (entropy γ)) {u | Physical γ u} :=
    (entropy_smooth hg).fderiv_of_isOpen (physical_open hg) (by decide)
  have ha : ContinuousOn A (strip (L-h) T) :=
    (hd.continuousOn.mono hphys).comp (rightMean_strip_continuous hh hl hc) hm
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hd.continuousOn.mono hphys)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := L-h)).exists_bound_of_continuousOn hp.continuousOn
  have hi := meanSlope_strip_integrable hh.le hu
  have he : Continuous (fun p : (State →L[ℝ] ℝ) × State => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hmeas : AEStronglyMeasurable (fun z => A z (meanSlope γ h U z.1 z.2))
      (volume.restrict (strip (L-h) T)) :=
    he.comp_aestronglyMeasurable ((ha.aestronglyMeasurable hs).prodMk hi.aestronglyMeasurable)
  refine ((hi.norm.const_mul M).const_mul B).mono'
    ((hp.comp continuous_snd).aestronglyMeasurable.mul hmeas) ?_
  filter_upwards [ae_restrict_mem hs] with z hz
  rw [norm_mul]
  exact mul_le_mul (hB _ (Ioo_subset_Icc_self hz.2))
    (((A z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM _ (hm hz)) (norm_nonneg _)))
    (norm_nonneg _) ((norm_nonneg _).trans (hB _ (Ioo_subset_Icc_self hz.2)))

/-- Integrate the pointwise entropy increment in space, then switch the order
of integration using the integrable spacetime rate. -/
theorem mean_entropy_time (hg : 1 < γ) (hT : 0 < T)
    (hh : 0 < h) (hl : h < L) (hu : Conserved γ L T U) (hc : TimeContinuous L T U)
    {K : Set State} (hK : IsCompact K) (hphys : K ⊆ {u | Physical γ u})
    (hval : ∀ t ∈ Icc 0 T, ∀ x ∈ Ioo 0 (L-h), rightMean h (U t) x ∈ K)
    {ψ : ℝ → ℝ} (hp : Continuous ψ)
    (ha : ∀ᵐ x ∂dx (L-h), AbsolutelyContinuousOnInterval (fun t => rightMean h (U t) x) 0 T ∧
      ∀ᵐ t ∂dx T, HasDerivAt (fun r => rightMean h (U r) x) (meanSlope γ h U t x) t) :
    (∫ x, ψ x * (entropy γ (rightMean h (U T) x) - entropy γ (rightMean h (U 0) x))
      ∂dx (L-h)) =
      (∫ t, ∫ x, ψ x * fderiv ℝ (entropy γ) (rightMean h (U t) x)
        (meanSlope γ h U t x) ∂dx (L-h) ∂dx T) ∧
    Integrable (fun t => ∫ x, ψ x * fderiv ℝ (entropy γ) (rightMean h (U t) x)
      (meanSlope γ h U t x) ∂dx (L-h)) (dx T) := by
  have hi := meanStrip_integrable hg hT hh hl hu hc hK hphys hval hp
  rw [IntegrableOn, Measure.volume_eq_prod, strip, ← Measure.prod_restrict] at hi
  refine ⟨?_, hi.integral_prod_left⟩
  unfold dx at ha ⊢
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [ha, ae_restrict_mem measurableSet_Ioo] with x hx hx'
  have he := entropy_ac_integral (v := fun t => meanSlope γ h U t x) hT hg hx.1
    (fun t ht => hphys (hval t ht x hx')) hx.2
  rw [he.2, integral_const_mul]
  rfl
end

end Conserved

theorem slope_control (hg : 1 < γ) (hk : closedBall p ρ ⊆ {u | Physical γ u}) :
    ∃ C : ℝ, 0 < C ∧ ∀ L h : ℝ, 0 < ρ → 0 < h → h < L →
      ∀ U : Path, ∀ t, Near L p ρ (U t) →
        Integrable (meanSlope γ h U t) (dx (L-h)) ∧
        (∫ x, ‖meanSlope γ h U t x‖ ∂dx (L-h)) ≤ C * ρ := by
  obtain ⟨M,hM⟩ := ((flux_smooth γ).mono hk).exists_lipschitzOnWith
    (by decide) (convex_closedBall p ρ) (isCompact_closedBall p ρ)
  refine ⟨(M : ℝ) + 1,by positivity,?_⟩
  intro L h hρ hh hl U t ht
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have hb : ∀ᵐ x ∂dx L, U t x ∈ closedBall p ρ := by
    filter_upwards [near_ae hρ.le ht] with x hx
    rw [mem_closedBall,dist_eq_norm]
    exact hx
  have hi := meanSlope_slice_integrable (U := U) (t := t) hh.le
    (local_flux_integrable hk ht.1 hb)
  have hv : tv L (U t) ≤ ENNReal.ofReal ρ := (le_add_left le_rfl).trans ht.2
  refine ⟨hi, le_trans (integral_mono_ae hi.norm
    ((tv_difference_integrable hh.le hv).norm.const_mul (h⁻¹ * (M : ℝ))) ?_) ?_⟩
  · have hs : Ioo 0 (L-h) ⊆ Ioo 0 L := Ioo_subset_Ioo le_rfl (sub_le_self L hh.le)
    have hm : MapsTo (fun x => x+h) (Ioo 0 (L-h)) (Ioo 0 L) :=
      fun _ hx => ⟨add_pos hx.1 hh, lt_sub_iff_add_lt.mp hx.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hb,
      ((measurePreserving_add_right volume h).quasiMeasurePreserving.restrict hm).ae hb]
      with x hx hy
    rw [meanSlope, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hh).le, mul_assoc, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (hM.norm_sub_le hy hx) (inv_pos.mpr hh).le
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (tv_translation hh hl hρ hv)
      (by positivity : 0 ≤ h⁻¹ * (M : ℝ))).trans ?_
    field_simp
    nlinarith


theorem conservation_timeLip (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (hm : StripMeasurable L T U) (hw : Conservation γ L T U) : TimeLip L T U := by
  have hu := conserved hρ hk hb hm hw
  obtain ⟨C,hC,est⟩ := slope_control hg hk
  refine ⟨fun t ht => (hb.2 t ht).1, C*ρ, by positivity, ?_⟩
  have h (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
      l1 L (U t) (U s) ≤ C * ρ * (t-s) := by
    have hl := l1_exhaust hL (hb.2 t ht).1 (hb.2 s hs).1
    have hr' : Tendsto (fun h : ℝ => C * ρ * (t-s) + h * ρ) (𝓝[>] 0)
        (𝓝 (C * ρ * (t-s))) := by
      have hcont : Continuous (fun h : ℝ => C * ρ * (t-s) + h * ρ) := by fun_prop
      simpa [ContinuousWithinAt] using hcont.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)
    apply le_of_tendsto_of_tendsto hl hr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hL)]
      with h hh hh'
    exact Conserved.profile_lip_interior hg hT hh hh' hu hb.1 hs ht hst
      (fun u ht' => (est L h hρ hh hh' U u (hb.2 u ht')).2) hρ
      ((le_add_left le_rfl).trans (hb.2 t ht).2) ((le_add_left le_rfl).trans (hb.2 s hs).2)
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h s hs t ht hst
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    simpa only [l1, norm_sub_rev (U s _) (U t _)] using h t ht s hs hts


end Glass.JumpSign12
