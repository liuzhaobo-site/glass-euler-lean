import Paper.Defs.Euler
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Spatial integration by parts for an absolutely continuous covector and vector. -/
noncomputable section
open Set MeasureTheory Filter
namespace Glass

variable {L : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem ac_space_differentiable {R : ℝ → E} (hL : 0 ≤ L)
    (hR : AbsolutelyContinuousOnInterval R 0 L) :
    ∀ᵐ x ∂dx L, DifferentiableAt ℝ R x := by
  rw [dx, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hR.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with x hx hx'
  apply hx
  rw [uIcc_of_le hL]
  exact Ioo_subset_Icc_self hx'

variable {A B : ℝ → E →L[ℝ] ℝ} {R : ℝ → E}

private theorem ac_space_component (hL : 0 ≤ L)
    (hA : AbsolutelyContinuousOnInterval A 0 L) (hR : AbsolutelyContinuousOnInterval R 0 L)
    (h₀ : A 0 = 0) (h₁ : A L = 0) (p : (E →L[ℝ] ℝ) →L[ℝ] ℝ) (q : E →L[ℝ] ℝ) :
    Integrable (fun x => p (A x) * q (deriv R x)) (dx L) ∧
    Integrable (fun x => p (deriv A x) * q (R x)) (dx L) ∧
    (∫ x, p (A x) * q (deriv R x) ∂dx L) =
      -(∫ x, p (deriv A x) * q (R x) ∂dx L) := by
  have ha := p.lipschitzWith.comp_absolutelyContinuousOnInterval hA
  have hr := q.lipschitzWith.comp_absolutelyContinuousOnInterval hR
  have hi := (hr.intervalIntegrable_deriv.continuousOn_mul ha.continuousOn)
  have hj := (ha.intervalIntegrable_deriv.mul_continuousOn hr.continuousOn)
  have he : (fun x => p (A x) * deriv (q ∘ R) x) =ᵐ[dx L]
      (fun x => p (A x) * q (deriv R x)) := by
    filter_upwards [ac_space_differentiable hL hR] with x hx
    rw [(q.hasFDerivAt.comp_hasDerivAt x hx.hasDerivAt).deriv]
  have hf : (fun x => deriv (p ∘ A) x * q (R x)) =ᵐ[dx L]
      (fun x => p (deriv A x) * q (R x)) := by
    filter_upwards [ac_space_differentiable hL hA] with x hx
    rw [(p.hasFDerivAt.comp_hasDerivAt x hx.hasDerivAt).deriv]
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioo_of_le hL).mp hi).congr he,
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hL).mp hj).congr hf, ?_⟩
  rw [← integral_congr_ae he, ← integral_congr_ae hf]
  have h := ha.integral_mul_deriv_eq_deriv_mul hr
  rw [intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hL,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h
  simpa only [Function.comp_apply, h₀, h₁, map_zero, zero_mul, sub_zero, zero_sub, dx] using h

/-- Integration by parts with no spatial boundary term. In particular this applies
to the Euler state space and its dual. -/
theorem ac_space_parts (hL : 0 ≤ L)
    (hA : AbsolutelyContinuousOnInterval A 0 L) (hR : AbsolutelyContinuousOnInterval R 0 L)
    (h₀ : A 0 = 0) (h₁ : A L = 0) :
    Integrable (fun x => A x (deriv R x)) (dx L) ∧
    Integrable (fun x => deriv A x (R x)) (dx L) ∧
    (∫ x, A x (deriv R x) ∂dx L) = -(∫ x, deriv A x (R x) ∂dx L) := by
  let b := Module.finBasis ℝ E
  let p := fun i => ContinuousLinearMap.apply ℝ ℝ (b i)
  let q := fun i => (b.coord i).toContinuousLinearMap
  have h (i) := ac_space_component hL hA hR h₀ h₁ (p i) (q i)
  have he (D : E →L[ℝ] ℝ) (v : E) : D v = ∑ i, p i D * q i v := by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  simp only [fun x => he (A x) (deriv R x), fun x => he (deriv A x) (R x)]
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1),
    integrable_finsetSum _ (fun i _ => (h i).2.1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1),
    integral_finsetSum _ (fun i _ => (h i).2.1), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => (h i).2.2)

theorem ac_space_weighted (hL : 0 ≤ L)
    (hB : AbsolutelyContinuousOnInterval B 0 L) (hR : AbsolutelyContinuousOnInterval R 0 L)
    {ψ : ℝ → ℝ} (hp : ContDiff ℝ 1 ψ) (hps : tsupport ψ ⊆ Ioo 0 L) :
    Integrable (fun x => ψ x * B x (deriv R x)) (dx L) ∧
    Integrable (fun x => deriv ψ x * B x (R x) + ψ x * deriv B x (R x)) (dx L) ∧
    (∫ x, ψ x * B x (deriv R x) ∂dx L) =
      -(∫ x, deriv ψ x * B x (R x) + ψ x * deriv B x (R x) ∂dx L) := by
  have h₀ : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl (0:ℝ)) (hps h).1)
  have h₁ : ψ L = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl L) (hps h).2)
  have hp' : AbsolutelyContinuousOnInterval ψ 0 L := hp.contDiffOn.absolutelyContinuousOnInterval
  have ha := hp'.smul hB
  obtain ⟨hi,hj,h⟩ := ac_space_parts hL ha hR (by simp [h₀]) (by simp [h₁])
  have he : (fun x => deriv (ψ • B) x (R x)) =ᵐ[dx L]
      (fun x => deriv ψ x * B x (R x) + ψ x * deriv B x (R x)) := by
    filter_upwards [ac_space_differentiable hL hB] with x hx
    rw [((hp.differentiable (by simp) x).hasDerivAt.smul hx.hasDerivAt).deriv]
    exact add_comm (ψ x * deriv B x (R x)) (deriv ψ x * B x (R x))
  exact ⟨hi, hj.congr he, h.trans (congrArg Neg.neg (integral_congr_ae he))⟩

/-- The two pieces involving the weight derivative and the covector derivative
can also be integrated separately. -/
theorem ac_space_weighted_split (hL : 0 ≤ L)
    (hB : AbsolutelyContinuousOnInterval B 0 L) (hR : AbsolutelyContinuousOnInterval R 0 L)
    {ψ : ℝ → ℝ} (hp : ContDiff ℝ 1 ψ) (hps : tsupport ψ ⊆ Ioo 0 L) :
    Integrable (fun x => deriv ψ x * B x (R x)) (dx L) ∧
    Integrable (fun x => ψ x * deriv B x (R x)) (dx L) ∧
    (∫ x, ψ x * B x (deriv R x) ∂dx L) =
      -(∫ x, deriv ψ x * B x (R x) ∂dx L) - (∫ x, ψ x * deriv B x (R x) ∂dx L) := by
  obtain ⟨_,hi,h⟩ := ac_space_weighted hL hB hR hp hps
  have hc := hB.continuousOn.clm_apply hR.continuousOn
  rw [uIcc_of_le hL] at hc
  have hj : Integrable (fun x => deriv ψ x * B x (R x)) (dx L) :=
    ((hp.continuous_deriv_one.continuousOn.mul hc).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hk : Integrable (fun x => ψ x * deriv B x (R x)) (dx L) := by
    simpa only [Pi.sub_def, add_sub_cancel_left] using hi.sub hj
  rw [integral_add hj hk] at h
  exact ⟨hj,hk,by linarith⟩

end Glass
