import Paper.Sections.WeakMoment
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Flux in the constant part of a waiting trajectory. -/
open MeasureTheory Set Filter
open scoped ContDiff
namespace Glass
variable {L T R : ℝ} {φ : Test}

theorem constant_tail (hL : 0 < L) (htr : T ≤ R) (hp : IsTest L R φ) (a b : ℝ) :
    IntegrableOn (fun z => a * fderiv ℝ φ z (1,0) + b * fderiv ℝ φ z (0,1))
      (Ico T R ×ˢ Ioo 0 L) ∧
    (∫ z in Ico T R ×ˢ Ioo 0 L,
      a * fderiv ℝ φ z (1,0) + b * fderiv ℝ φ z (0,1)) =
        -(∫ x, a * φ (T,x) ∂dx L) := by
  have hi (w : ℝ × ℝ) : IntegrableOn (fun z => fderiv ℝ φ z w)
      (Ico T R ×ˢ Ioo 0 L) volume :=
    (((hp.1.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hp.2.1.fderiv_apply ℝ w)).integrableOn
  have hi₁ := (hi (1,0)).const_mul a
  have hi₂ := (hi (0,1)).const_mul b
  refine ⟨hi₁.add hi₂, ?_⟩
  rw [integral_add hi₁ hi₂, Measure.volume_eq_prod]
  have ht (x : ℝ) : (∫ t in Ico T R, fderiv ℝ φ (t,x) (1,0)) = -φ (T,x) := by
    have hc : Continuous (fun t => fderiv ℝ φ (t,x) (1,0)) :=
      ((hp.1.continuous_fderiv (by simp)).clm_apply continuous_const).comp
        (continuous_id.prodMk continuous_const)
    have hd (t : ℝ) : HasDerivAt (fun r => φ (r,x)) (fderiv ℝ φ (t,x) (1,0)) t :=
      ((hp.1.differentiable (by simp) (t,x)).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    have hr : φ (R,x) = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl R) (hp.2.2 h).1.2)
    rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le htr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (hc.intervalIntegrable _ _), hr, zero_sub]
  have hx (t : ℝ) : (∫ x in Ioo 0 L, fderiv ℝ φ (t,x) (0,1)) = 0 := by
    have hc : Continuous (fun x => fderiv ℝ φ (t,x) (0,1)) :=
      ((hp.1.continuous_fderiv (by simp)).clm_apply continuous_const).comp
        (continuous_const.prodMk continuous_id)
    have hd (x : ℝ) : HasDerivAt (fun y => φ (t,y)) (fderiv ℝ φ (t,x) (0,1)) x :=
      ((hp.1.differentiable (by simp) (t,x)).hasFDerivAt).comp_hasDerivAt x
        ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
    have hr : φ (t,L) = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl L) (hp.2.2 h).2.2)
    have hl : φ (t,0) = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl (0:ℝ)) (hp.2.2 h).2.1)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        (hc.intervalIntegrable _ _), hr, hl, sub_zero]
  have hi' := hi (1,0)
  have hj' := hi (0,1)
  rw [Measure.volume_eq_prod] at hi' hj'
  rw [integral_const_mul, integral_const_mul, setIntegral_prod _ hi',
    setIntegral_prod _ hj']
  have hswap : Integrable (fun z : ℝ × ℝ => fderiv ℝ φ z (1,0))
      ((volume.restrict (Ico T R)).prod (dx L)) := by
    rw [dx,Measure.prod_restrict]
    exact hi'
  unfold dx at hswap ⊢
  rw [integral_integral_swap (f := fun t x => fderiv ℝ φ (t,x) (1,0)) hswap]
  simp_rw [ht, hx, integral_zero, mul_zero, add_zero, integral_neg, integral_const_mul,
    mul_neg]

end Glass

