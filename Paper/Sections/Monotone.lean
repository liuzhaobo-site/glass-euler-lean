import Paper.Sections.TimeTest
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support

open Set MeasureTheory
open scoped ContDiff
namespace Glass

/-- Localize the distributional derivative test to an arbitrary subinterval.
The derivative of the translated test vanishes even at the two new endpoints. -/
theorem time_test_mono {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (hw : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo 0 T →
      (∀ t, 0 ≤ θ t) → (∫ t in Ioo (0:ℝ) T, f t * deriv θ t) ≤ 0) :
    MonotoneOn f (Icc 0 T) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  let g : ℝ → ℝ := fun x => f (x + s)
  have hgc : ContinuousOn g (Icc 0 (t-s)) := by
    refine hf.comp (f := fun x : ℝ => x+s) (continuous_id.add continuous_const).continuousOn ?_
    intro x hx
    change x+s ∈ Icc 0 T
    exact ⟨add_nonneg hx.1 hs.1, (add_le_of_le_sub_right hx.2).trans ht.2⟩
  have hgw : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo 0 (t-s) → (∀ x, 0 ≤ θ x) →
      (∫ x in Ioo 0 (t-s), g x * deriv θ x) ≤ 0 := by
    intro θ hθ _ hθs hθp
    let ψ : ℝ → ℝ := fun x => θ (x-s)
    have hψ : ContDiff ℝ ∞ ψ := hθ.comp (contDiff_id.sub contDiff_const)
    have hψs : tsupport ψ ⊆ Ioo s t := by
      intro x hx
      have hh : x-s ∈ tsupport θ :=
        tsupport_comp_subset_preimage (f := fun y : ℝ => y-s) θ
          (continuous_id.sub continuous_const) hx
      obtain ⟨h₁,h₂⟩ := hθs hh
      exact ⟨sub_pos.mp h₁, (sub_lt_sub_iff_right s).mp h₂⟩
    have hψT := hψs.trans (Ioo_subset_Ioo hs.1 ht.2)
    have hψc : HasCompactSupport ψ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ)
        (hψT.trans Ioo_subset_Icc_self)
    have h := hw ψ hψ hψc hψT (fun x => hθp (x-s))
    let F := fun x => f x * deriv ψ x
    have hall {a b : ℝ} (hsub : tsupport ψ ⊆ Ioo a b) (hab : a < b) :
        (∫ x in a..b, F x) = ∫ x, F x := by
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      exact mul_eq_zero_of_right _ (deriv_of_notMem_tsupport (mt (@hsub x) hx))
    have htrans : (fun x => g x * deriv θ x) = (fun x => F (x+s)) := by
      funext x
      simp only [g, F, ψ, deriv_comp_sub_const, add_sub_cancel_right]
    change (∫ x in Ioo 0 T, F x) ≤ 0 at h
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
      hall hψT hT] at h
    rw [htrans, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (sub_nonneg.mpr hlt.le),
      intervalIntegral.integral_comp_add_right F s, zero_add, sub_add_cancel, hall hψs hlt]
    exact h
  simpa only [g, zero_add, sub_add_cancel] using time_test (sub_pos.mpr hlt) hgc hgw

end Glass

