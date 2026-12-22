import Paper.Sections.ConeTest
import Paper.Sections.Weighted
import Paper.Sections.Monotone

open MeasureTheory Set Filter
open scoped ContDiff
namespace Glass

variable {γ L T a b C : ℝ} {U : Path} {u : State}

theorem cone_of_integral (hg : 1 < γ) (hT : 0 < T) (hu : Admissible γ L T U)
    (hc : TimeContinuous L T U) (hp : Physical γ u)
    (hi : ∀ᵐ x ∂dx L, x ∈ Ioo a b → U 0 x = u)
    (hw : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo 0 T →
      (∀ t, 0 ≤ θ t) → 0 ≤ ∫ t in Ioo (0:ℝ) T,
        (∫ x, relativeEntropy γ u (U t x) * coneWeight a b C (t,x) ∂dx L) * deriv θ t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ x ∂dx L, x ∈ Ioo (a+C*t) (b-C*t) → U t x = u := by
  let g := fun (s x : ℝ) => relativeEntropy γ u (U s x) * coneWeight a b C (s,x)
  have he := (relative_pair hg u).1
  have hcont := (coneWeight_smooth a b C).continuous
  have hb (z : ℝ × ℝ) : ‖coneWeight a b C z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (coneWeight_nonneg _ _ _ _)]
    exact coneWeight_le_one _ _ _ _
  have hmoment : ContinuousOn (fun s => ∫ x, g s x ∂dx L) (Icc 0 T) :=
    weighted_continuous hg hu hc (relative_meas γ u) he hcont hb
  have hm : MonotoneOn (fun s => -(∫ x, g s x ∂dx L)) (Icc 0 T) := by
    apply time_test_mono hT hmoment.neg
    intro θ hθ hθc hθs hθn
    simp only [Pi.neg_apply, neg_mul, integral_neg, neg_nonpos]
    exact hw θ hθ hθc hθs hθn
  have hzero : (∫ x, g 0 x ∂dx L) = 0 := by
    have hz : g 0 =ᵐ[dx L] (fun _ => (0:ℝ)) := by
      filter_upwards [hi] with x hx
      by_cases h : x ∈ Ioo a b
      · simp [g, hx h, relativeEntropy]
      · simp [g, coneWeight_zero_initial (C := C) h]
    rw [integral_congr_ae hz, integral_zero]
  obtain ⟨K,_,hphys,hval⟩ := hu.2.1
  have hn : 0 ≤ᵐ[dx L] g t := by
    filter_upwards [hval t ht] with x hx
    exact mul_nonneg (relativeEntropy_nonneg hg hp (hphys hx)) (coneWeight_nonneg _ _ _ _)
  have hi' : Integrable (g t) (dx L) :=
    (slice_integrable hu hc (relative_meas γ u) he.continuousOn ht).mul_bdd
      (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun x => hb (t,x))
  have hle : (∫ x, g t x ∂dx L) ≤ 0 :=
    (neg_le_neg_iff.mp (hm (left_mem_Icc.mpr hT.le) ht ht.1)).trans_eq hzero
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi').mp
    (hle.antisymm (integral_nonneg_of_ae hn))
  filter_upwards [hz,hval t ht] with x hx hk
  intro h
  have hw' : 0 < coneWeight a b C (t,x) := coneWeight_pos_iff.mpr h
  exact (relativeEntropy_eq_zero_iff hg hp (hphys hk)).mp
    ((mul_eq_zero.mp hx).resolve_right hw'.ne')

end Glass
