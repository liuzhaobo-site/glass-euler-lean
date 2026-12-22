import Paper.Sections.Transverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.MeanValue

/-! §9.2. A complete crossing at bounded speed gives a lower bound on the
integrated density. The signed separation need not be monotone. -/
noncomputable section
open Set MeasureTheory Filter
namespace Glass

variable {φ X : ℝ → ℝ} {r H K : ℝ}

theorem slow_pass_ac (hH : 0 ≤ H) (hr : 0 < r) (hK : 0 < K)
    (hc : Continuous φ) (hn : ∀ x, 0 ≤ φ x) (hp : (∫ x, φ x) = 1)
    (hs : ∀ x, r ≤ |x| → φ x = 0)
    (hX : AbsolutelyContinuousOnInterval X 0 H)
    (hv : ∀ᵐ t ∂volume.restrict (Ioo 0 H), deriv X t ≤ K)
    (h₀ : X 0 ≤ -r) (h₁ : r ≤ X H) :
    1/K ≤ ∫ t in Ioo 0 H, φ (X t) := by
  have hsub : Function.support φ ⊆ Ioo (X 0) (X H) := by
    intro x hx
    have h := abs_lt.mp (lt_of_not_ge fun h => hx (hs x h))
    exact ⟨h₀.trans_lt h.1,h.2.trans_le h₁⟩
  have hmass : (∫ x in X 0..X H, φ x) = 1 := by
    rw [intervalIntegral.integral_of_le (by linarith : X 0 ≤ X H),
      integral_Ioc_eq_integral_Ioo,setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => not_ne_iff.mp fun h => hx (hsub h))]
    exact hp
  let A := fun y => ∫ x in X 0..y, φ x
  have hA (x : ℝ) : HasDerivAt A (φ x) x := (hc.integral_hasStrictDerivAt _ _).hasDerivAt
  have hcomp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (hsub.trans Ioo_subset_Icc_self)
  obtain ⟨B,hB⟩ := hcomp.exists_bound_of_continuous hc
  have hLip : LipschitzWith ⟨B,(norm_nonneg _).trans (hB 0)⟩ A := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun x => (hA x).differentiableAt) ?_
    intro x
    rw [(hA x).deriv]
    exact hB x
  have hd := hLip.comp_absolutelyContinuousOnInterval hX
  have hle : deriv (A ∘ X) ≤ᵐ[volume.restrict (Ioo 0 H)] fun t => K * φ (X t) := by
    filter_upwards [hv,ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hX.ae_differentiableAt]
      with t ht ht' hx
    rw [uIcc_of_le hH] at hx
    rw [((hA _).comp t (hx (Ioo_subset_Icc_self ht')).hasDerivAt).deriv,mul_comm]
    exact mul_le_mul_of_nonneg_right ht (hn _)
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hH).mp hd.intervalIntegrable_deriv
  have hXc := hX.continuousOn
  rw [uIcc_of_le hH] at hXc
  have hj := (hc.comp_continuousOn hXc).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    (μ := volume)
  have h := integral_mono_ae hi (hj.const_mul K) hle
  rw [← integral_Ioc_eq_integral_Ioo (f := deriv (A ∘ X)),
    ← intervalIntegral.integral_of_le hH,hd.integral_deriv_eq_sub,integral_const_mul] at h
  rw [div_le_iff₀ hK,mul_comm]
  simpa only [Function.comp_apply,A,hmass,intervalIntegral.integral_same,sub_zero] using h

theorem slow_pass (hH : 0 ≤ H) (hr : 0 < r)
    (hc : Continuous φ) (hn : ∀ x, 0 ≤ φ x) (hp : (∫ x, φ x) = 1)
    (hs : ∀ x, r ≤ |x| → φ x = 0) (hX : LipschitzOnWith 3 X (Icc 0 H))
    (h₀ : X 0 ≤ -r) (h₁ : r ≤ X H) :
    (1:ℝ)/3 ≤ ∫ t in Ioo 0 H, φ (X t) := by
  have hx : LipschitzOnWith 3 X (uIcc 0 H) := by rwa [uIcc_of_le hH]
  refine slow_pass_ac hH hr (by norm_num) hc hn hp hs hx.absolutelyContinuousOnInterval
    ?_ h₀ h₁
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  refine (le_abs_self _).trans ?_
  simpa only [Real.norm_eq_abs,NNReal.coe_ofNat] using
    norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hX

end Glass
