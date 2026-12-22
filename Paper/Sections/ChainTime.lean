import Paper.Sections.MeanDerivative
import Paper.Sections.RelativeFlux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Entropy increments along absolutely continuous paths of physical states. -/

open MeasureTheory Set Filter
namespace Glass

theorem entropy_ac_integral {γ T : ℝ} {F v : ℝ → State} (hT : 0 < T) (hg : 1 < γ)
    (hac : AbsolutelyContinuousOnInterval F 0 T) (hk : ∀ t ∈ Icc 0 T, Physical γ (F t))
    (hv : ∀ᵐ t ∂dx T, HasDerivAt F (v t) t) :
    Integrable (fun t => fderiv ℝ (entropy γ) (F t) (v t)) (dx T) ∧
      entropy γ (F T) - entropy γ (F 0) =
        ∫ t, fderiv ℝ (entropy γ) (F t) (v t) ∂dx T := by
  have hK : IsCompact (F '' uIcc 0 T) := isCompact_uIcc.image_of_continuousOn hac.continuousOn
  have hsub : F '' uIcc 0 T ⊆ {u | Physical γ u} := by
    rw [uIcc_of_le hT.le]
    exact image_subset_iff.mpr fun t ht => hk t ht
  have hd : ContDiffOn ℝ 1 (entropy γ) {u | Physical γ u} :=
    (entropy_smooth hg).of_le (by decide)
  obtain ⟨C, hC⟩ := ((hd.locallyLipschitzOn (physical_convex hg)).mono
    hsub).exists_lipschitzOnWith_of_compact hK
  have hs : AbsolutelyContinuousOnInterval (entropy γ ∘ F) 0 T :=
    hC.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hac
  have he : deriv (entropy γ ∘ F) =ᵐ[dx T] (fun t => fderiv ℝ (entropy γ) (F t) (v t)) := by
    unfold dx at hv ⊢
    filter_upwards [hv, ae_restrict_mem measurableSet_Ioo] with t ht h₀
    have hd' := (hd.contDiffAt ((physical_open hg).mem_nhds
      (hk t (Ioo_subset_Icc_self h₀)))).differentiableAt one_ne_zero
    exact (hd'.hasFDerivAt.comp_hasDerivAt t ht).deriv
  have hi : Integrable (deriv (entropy γ ∘ F)) (dx T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hs.intervalIntegrable_deriv
  refine ⟨hi.congr he, ?_⟩
  rw [← integral_congr_ae he, dx, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hT.le, hs.integral_deriv_eq_sub]
  rfl

end Glass
