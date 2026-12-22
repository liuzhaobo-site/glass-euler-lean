import Paper.Sections.MixIntegral
import Paper.Sections.ReconstructionBound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! §8.2. Drift of the spatial mean from the equation in (7.3).
The time interval is bounded and no time derivative at a cut is required. -/
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator
namespace Glass
set_option backward.isDefEq.respectTransparency false

/-- Scalarize along a norming functional of the increment. This gives
the exact speed bound in the chosen norm without a dimension factor. -/
theorem ac_drift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : ℝ → E} {s t D : ℝ}
    (hst : s ≤ t) (ha : AbsolutelyContinuousOnInterval A s t)
    (hd : ∀ᵐ u ∂volume.restrict (Icc s t), ‖deriv A u‖ ≤ D) :
    ‖A t - A s‖ ≤ D * (t-s) := by
  obtain ⟨g,hg,he⟩ := exists_dual_vector'' ℝ (A t - A s)
  change g (A t - A s) = ‖A t - A s‖ at he
  have h := g.lipschitzWith.comp_absolutelyContinuousOnInterval ha
  have hb : ∀ᵐ u, u ∈ uIoc s t → ‖deriv (g ∘ A) u‖ ≤ D := by
    filter_upwards [ha.boundedVariationOn.ae_differentiableAt_of_mem_uIcc,
      (ae_restrict_iff' measurableSet_Icc).mp hd] with u hu hd' hm
    have hi := uIoc_subset_uIcc hm
    rw [(g.hasFDerivAt.comp_hasDerivAt u (hu hi).hasDerivAt).deriv]
    rw [uIcc_of_le hst] at hi
    exact (g.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hg).trans (hd' hi))
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const_ae hb
  rw [h.integral_deriv_eq_sub,Function.comp_apply,Function.comp_apply,← map_sub,he,
      Real.norm_of_nonneg (norm_nonneg _),abs_of_nonneg (sub_nonneg.mpr hst)] at hi
  exact hi

attribute [local instance] gasMatrixOpTopology
variable {H B K V C : ℝ} {P : GasMatrix} {A : ℝ → GasMatrix}
    {Z Φ : ℝ → ℝ → GasMatrix}

theorem mean_flux_bound {U F : ℝ → GasMatrix} (hb : 0 ≤ B)
    (hc : Continuous U) (hf : Continuous F) (hu : ∀ x, ‖U x‖ ≤ B)
    (hi : Integrable F) (hk : (∫ x, ‖F x‖) ≤ K * V) :
    ‖∫ x in (0:ℝ)..1, U x * F x‖ ≤ B * (K*V) := by
  have h := (hc.mul hf).intervalIntegrable (μ := volume) (0:ℝ) 1
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  calc
    _ ≤ ∫ x in uIoc (0:ℝ) 1, B * ‖F x‖ := by
      apply integral_mono h.norm.def' (hi.norm.integrableOn.const_mul B)
      exact fun x => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hu x) (norm_nonneg _))
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral hi.norm
        (Eventually.of_forall fun _ => norm_nonneg _)).trans hk) hb

theorem mean_drift (hH : 0 ≤ H) (hb : 0 ≤ B) (hk : 0 ≤ K) (hv : 0 ≤ V)
    (ha : AbsolutelyContinuousOnInterval A 0 H) (h₀ : A 0 = P)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 H), deriv A t = -(∫ x in (0:ℝ)..1, Z t x * Φ t x))
    (hz : ∀ t ∈ Icc 0 H, Continuous (Z t) ∧ Continuous (Φ t) ∧
      (∀ x, ‖Z t x‖ ≤ B) ∧ Integrable (Φ t) ∧ (∫ x, ‖Φ t x‖) ≤ K * V) :
    ∀ t ∈ Icc 0 H, ‖A t-P‖ ≤ H*B*K*V := by
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc 0 H := by
    rw [uIcc_of_le ht.1,uIcc_of_le hH]
    exact Icc_subset_Icc_right ht.2
  have hder : ∀ᵐ u ∂volume.restrict (Icc 0 t), ‖deriv A u‖ ≤ B * (K*V) := by
    apply ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2)
    filter_upwards [hd,ae_restrict_mem measurableSet_Icc] with u hu hmem
    rw [hu,norm_neg]
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hz u hmem
    exact mean_flux_bound hb h₁ h₂ h₃ h₄ h₅
  have hl := ac_drift ht.1 (ha.mono hsub) hder
  rw [h₀,sub_zero] at hl
  exact hl.trans ((mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ B*(K*V))).trans_eq
    (by ring))

theorem spatial_drift (hm : ∀ t ∈ Icc 0 H, ‖A t-P‖ ≤ H*B*K*V)
    (hz : ∀ t ∈ Icc 0 H, ∀ x, ‖Z t x-A t‖ ≤ C*V) :
    ∀ t ∈ Icc 0 H, ∀ x, ‖Z t x-P‖ ≤ (H*B*K+C)*V := by
  intro t ht x
  exact (norm_sub_le_norm_sub_add_norm_sub _ (A t) _).trans
    ((add_le_add (hz t ht x) (hm t ht)).trans_eq (by ring))

end Glass
