import Paper.Sections.WeakMoment

/-! Endpoint terms for cutting the Euler equations at a strong time trace. -/
open Set MeasureTheory Filter
open scoped ContDiff
namespace Glass

variable {γ L T : ℝ} {U : Path}

/-- Trace inequality with the sign convention of Glass.weak. -/
theorem cut_time_le {M B : ℝ → ℝ} (hT : 0 < T)
    (hm : ContinuousOn M (Icc 0 T)) (hi : IntegrableOn B (Ioo 0 T))
    (hw : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo 0 T →
      (∀ r, 0 ≤ θ r) → 0 ≤ (∫ r in Ioo (0:ℝ) T, M r * deriv θ r) +
        (∫ r in Ioo (0:ℝ) T, B r * θ r)) :
    M T - M 0 ≤ ∫ r in Ioo (0:ℝ) T, B r := by
  let P := fun t => ∫ r in (0:ℝ)..t, B r
  have hb : IntervalIntegrable B volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hi
  have hp : AbsolutelyContinuousOnInterval P 0 T :=
    hb.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hc := hp.continuousOn
  rw [uIcc_of_le hT.le] at hc
  have hin : P 0 - M 0 ≤ P T - M T := by
    refine time_test hT (f := fun t => P t - M t) (hc.sub hm) ?_
    intro θ hθ hk hs hn
    have hθa : AbsolutelyContinuousOnInterval θ 0 T :=
      (hθ.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
    have h₀ : θ 0 = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl (0:ℝ)) (hs h).1)
    have h₁ : θ T = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl T) (hs h).2)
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
    rw [integral_sub (f := fun x => P x * deriv θ x) (g := fun x => M x * deriv θ x)
      (μ := volume.restrict (Ioo 0 T)) ((hc.mul hd).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((hm.mul hd).integrableOn_Icc.mono_set Ioo_subset_Icc_self), hpart]
    linarith only [hw θ hθ hk hs hn]
  simp only [P, intervalIntegral.integral_same] at hin
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
  linarith only [hin]

/-- Exact trace identity for a conservation law. -/
theorem cut_time_eq {M B : ℝ → ℝ} (hT : 0 < T)
    (hm : ContinuousOn M (Icc 0 T)) (hi : IntegrableOn B (Ioo 0 T))
    (hw : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo 0 T →
      (∫ r in Ioo (0:ℝ) T, M r * deriv θ r) + (∫ r in Ioo (0:ℝ) T, B r * θ r) = 0) :
    M T - M 0 = ∫ r in Ioo (0:ℝ) T, B r := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
  exact weak_time_increment hT hm hi hw (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT.le

/-- The entropy definition controls the pair only on physical states. -/
theorem physical_measurable_extension (hg : 1 < γ) {E : State → ℝ}
    (he : ContinuousOn E {u | Physical γ u}) :
    ∃ G : State → ℝ, Measurable G ∧ EqOn G E {u | Physical γ u} := by
  classical
  let K := {u | Physical γ u}
  refine ⟨K.piecewise E (fun _ => 0),
    he.measurable_piecewise continuousOn_const (physical_open hg).measurableSet, ?_⟩
  exact fun _ hx => piecewise_eq_of_mem K E (fun _ => 0) hx

/-- The spatial pairing is continuous up to the two ends of a time slab,
including tests that do not vanish at either end. -/
theorem cut_moment_continuous (hg : 1 < γ) (hu : Admissible γ L T U)
    (hc : TimeContinuous L T U) {E : State → ℝ}
    (he : ContDiffOn ℝ ∞ E {u | Physical γ u}) {ψ : Test}
    (hp : Continuous ψ) (hpc : HasCompactSupport ψ) :
    ContinuousOn (fun t => ∫ x, E (U t x) * ψ (t,x) ∂dx L) (Icc 0 T) := by
  obtain ⟨G,hm,hgE⟩ := physical_measurable_extension hg he.continuousOn
  have hG : ContDiffOn ℝ ∞ G {u | Physical γ u} := he.congr (fun _ hx => hgE hx)
  obtain ⟨B,hB⟩ := hpc.exists_bound_of_continuous hp
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB (0,0))
  have hD : 0 < B+1 := by positivity
  let w := fun z : ℝ × ℝ => ψ z / (B+1)
  have hw : Continuous w := hp.div_const _
  have hb : ∀ z, ‖w z‖ ≤ 1 := by
    intro z
    rw [show w z = ψ z / (B+1) from rfl, norm_div, Real.norm_of_nonneg hD.le,
      div_le_iff₀ hD, one_mul]
    exact (hB _).trans (le_add_of_nonneg_right zero_le_one)
  have h := (weighted_continuous hg hu hc hm hG hw hb).mul
    (continuousOn_const (c := B+1))
  refine h.congr ?_
  intro t ht
  change _ = (∫ x, G (U t x) * w (t,x) ∂dx L) * (B+1)
  rw [← integral_mul_const]
  apply integral_congr_ae
  obtain ⟨K,_,hsub,hval⟩ := hu.2.1
  filter_upwards [hval t ht] with x hx
  simp only [w, hgE (hsub hx), mul_assoc, div_mul_cancel₀ _ hD.ne']

end Glass
