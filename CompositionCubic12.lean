import AxisZero12
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
open Real Set
open scoped Topology
noncomputable section
namespace Glass.Interaction12

/-- A second-order matching jet of an elementary shock map gives a cubic
composition defect. This estimate remains uniform when one wave is much smaller. -/
theorem composition_cubic {f R : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hR : ContDiff ℝ 2 R)
    (hf0 : f 0 = 0) (hR0 : R 0 = 1)
    (hjet : deriv (deriv f) 0 = deriv R 0 * deriv f 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ r → 0 ≤ b → b ≤ r →
      |f (a+b)-f a-R a*f b| ≤ C*a*b*(a+b) := by
  let H (p : ℝ × ℝ) := deriv f (p.1+p.2)-R p.1*deriv f p.2
  have hf₃ : ContDiff ℝ (2+1) f := hf
  have hdf : ContDiff ℝ 2 (deriv f) := hf₃.deriv'
  have hH : ContDiff ℝ 2 H := by
    unfold H
    exact (hdf.comp (show ContDiff ℝ 2 (fun p : ℝ × ℝ => p.1+p.2) by fun_prop)).sub ((hR.comp contDiff_fst).mul (hdf.comp contDiff_snd))
  have hzero (b : ℝ) : H (0,b) = 0 := by simp [H,hR0]
  have hj : fderiv ℝ H (0,0) (1,0) = 0 := by
    have hd : HasDerivAt (fun a : ℝ => H (a,0)) 0 0 := by
      have hh := ((hdf.differentiable (by decide) 0).hasDerivAt).sub
        ((hR.differentiable (by decide) 0).hasDerivAt.mul_const (deriv f 0))
      convert hh using 1
      · funext x; simp [H]
      · exact (sub_eq_zero.mpr hjet).symm
    have h := (hH.differentiable (by decide) (0,0)).hasFDerivAt.comp_hasDerivAt (f := fun a : ℝ => (a,0)) 0
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 (0:ℝ)))
    exact h.unique hd
  obtain ⟨r,C,hr,hC,bound⟩ := axis_zero hH.contDiffAt hzero hj
  refine ⟨r,C,hr,hC,?_⟩
  intro a b ha ha' hb hb'
  let G (t : ℝ) := f (a+t)-f a-R a*f t
  have hder (t : ℝ) (_ : t ∈ Icc 0 b) : HasDerivWithinAt G (H (a,t)) (Icc 0 b) t := by
    have h₁ : HasDerivAt (fun t : ℝ => f (a+t)) (deriv f (a+t)) t := by
      have hh : HasDerivAt (fun z : ℝ => a+z) 1 t := (hasDerivAt_id' t).const_add a
      convert ((hf.differentiable (by decide) (a+t)).hasDerivAt.comp (h := fun z : ℝ => a+z) t hh) using 1 <;> first | rfl | simp [Function.comp_apply] | ring
    have h₂ : HasDerivAt (fun t : ℝ => R a*f t) (R a*deriv f t) t :=
      (hf.differentiable (by decide) t).hasDerivAt.const_mul (R a)
    exact ((h₁.sub_const (f a)).sub h₂).hasDerivWithinAt
  have hB (t : ℝ) (ht : t ∈ Icc 0 b) : ‖H (a,t)‖ ≤ C*a*(a+b) :=
    (bound a t ha ha' ht.1 (ht.2.trans hb')).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right ht.2 a) (by positivity))
  have hz : G 0 = 0 := by simp [G,hf0]
  have h := (convex_Icc (0:ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le hder hB ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩
  rw [hz,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_nonneg hb] at h
  unfold G at h
  nlinarith only [h]
end Glass.Interaction12
