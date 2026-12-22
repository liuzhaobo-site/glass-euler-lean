import Paper.Sections.ConeIntegral
import Paper.Sections.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Exact time increments of spatial moments for the three conservation laws. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace Glass

variable {γ L T : ℝ} {U : Path}

/-- A continuous scalar moment with a given integrable distributional derivative
satisfies the increment formula on the whole closed time interval. -/
theorem weak_time_increment {M B : ℝ → ℝ} (hT : 0 < T)
    (hm : ContinuousOn M (Icc 0 T)) (hi : IntegrableOn B (Ioo 0 T))
    (hw : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo 0 T →
      (∫ r in Ioo (0:ℝ) T, M r * deriv θ r) + (∫ r in Ioo (0:ℝ) T, B r * θ r) = 0)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    M t - M s = ∫ r in s..t, B r := by
  let P := fun t => ∫ r in (0:ℝ)..t, B r
  have hb : IntervalIntegrable B volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hi
  have hp : AbsolutelyContinuousOnInterval P 0 T :=
    hb.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hc := hp.continuousOn
  rw [uIcc_of_le hT.le] at hc
  have hmp : ContinuousOn (fun r => M r - P r) (Icc 0 T) := hm.sub hc
  have hz (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hk : HasCompactSupport θ)
      (hθs : tsupport θ ⊆ Ioo 0 T) :
      (∫ r in Ioo (0:ℝ) T, (M r - P r) * deriv θ r) = 0 := by
    have hθa : AbsolutelyContinuousOnInterval θ 0 T :=
      (hθ.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
    have h₀ : θ 0 = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl (0:ℝ)) (hθs h).1)
    have h₁ : θ T = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl T) (hθs h).2)
    have heq : (∫ x in (0:ℝ)..T, deriv P x * θ x) = ∫ x in (0:ℝ)..T, B x * θ x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hb.ae_hasDerivAt_integral] with x hx hx'
      exact congrArg (fun z => z * θ x) (hx (uIoc_subset_uIcc hx') 0 left_mem_uIcc).deriv
    have hpart := hp.integral_mul_deriv_eq_deriv_mul hθa
    rw [heq, h₀, h₁, mul_zero, mul_zero, sub_zero, zero_sub,
      intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hpart
    have hd := (hθ.continuous_deriv (by simp)).continuousOn (s := Icc 0 T)
    simp_rw [sub_mul]
    rw [integral_sub (f := fun x => M x * deriv θ x) (g := fun x => P x * deriv θ x)
      (μ := volume.restrict (Ioo 0 T)) ((hm.mul hd).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((hc.mul hd).integrableOn_Icc.mono_set Ioo_subset_Icc_self), hpart, sub_neg_eq_add]
    exact hw θ hθ hk hθs
  have hup := time_test_mono hT hmp (fun θ ha hk ha' _ => (hz θ ha hk ha').le)
  have hdown : MonotoneOn (fun r => -(M r - P r)) (Icc 0 T) := by
    apply time_test_mono hT hmp.neg
    intro θ ha hk ha' _
    change (∫ r in Ioo (0:ℝ) T, -(M r - P r) * deriv θ r) ≤ 0
    simp only [neg_mul, integral_neg, hz θ ha hk ha', neg_zero, le_refl]
  have hsub : M s - P s = M t - P t :=
    le_antisymm (hup hs ht hst) (neg_le_neg_iff.mp (hdown hs ht hst))
  have hpt : P t - P s = ∫ r in s..t, B r := by
    rw [← uIcc_of_le hT.le] at hs ht
    exact intervalIntegral.integral_interval_sub_left
      (hb.mono_set (uIcc_subset_uIcc_left ht)) (hb.mono_set (uIcc_subset_uIcc_left hs))
  linarith

theorem spatial_moment_continuous (hg : 1 < γ) (hu : Admissible γ L T U)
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
    (hu : Admissible γ L T U) (hc : TimeContinuous L T U)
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
  have hw := hu.2.2.1 i φ hφ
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

end Glass
