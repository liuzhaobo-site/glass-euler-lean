import Next.TiltCompare
import Mathlib.Analysis.Normed.Operator.Prod

/-! §6.2. Derivative of the combined acoustic and stationary coordinates
with respect to physical time and position. -/
noncomputable section
namespace Glass.Tilt

def pack (q v : Plane → ℝ) (S : ℝ → ℝ) (p : Plane) := ((q p,v p),S p.2)

theorem pack_bound {q v : Plane → ℝ} {S : ℝ → ℝ} {z : Plane} {A B C : ℝ}
    (hq : DifferentiableAt ℝ q z) (hv : DifferentiableAt ℝ v z)
    (hs : DifferentiableAt ℝ S z.2) (ha : ‖fderiv ℝ q z‖ ≤ A)
    (hb : ‖fderiv ℝ v z‖ ≤ B) (hc : |deriv S z.2| ≤ C) :
    DifferentiableAt ℝ (pack q v S) z ∧
      ‖fderiv ℝ (pack q v S) z‖ ≤ max (max A B) C := by
  have ht : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have h : HasFDerivAt (pack q v S) (((fderiv ℝ q z).prod (fderiv ℝ v z)).prod
      ((fderiv ℝ S z.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) z :=
    (hq.hasFDerivAt.prodMk hv.hasFDerivAt).prodMk (hs.hasFDerivAt.comp z ht)
  refine ⟨h.differentiableAt,?_⟩
  rw [h.fderiv, ContinuousLinearMap.opNorm_prod, Prod.norm_def,
    ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  refine max_le_max (max_le_max ha hb) ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
  rw [← Real.norm_eq_abs, norm_deriv_eq_norm_fderiv] at hc
  exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)).trans hc

end Glass.Tilt
