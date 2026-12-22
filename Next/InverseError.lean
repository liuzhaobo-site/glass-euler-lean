import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Bounds

open Filter Set Metric
open scoped Topology
namespace Glass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]

theorem inverse_error {F : E → E → E} (p : E)
    (hf : ContDiff ℝ 1 (Function.uncurry F))
    (hi : Function.Injective (fderiv ℝ (F p) 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : E × E × E in 𝓝 (p,0,F p 0),
      ∃ a : E, F z.1 a = z.2.2 ∧ ‖a-z.2.1‖ ≤ C * ‖z.2.2 - F z.1 z.2.1‖ := by
  let H (x : E × E) := (x.1,F x.1 x.2)
  let u : E × E := (p,0)
  have hh : ContDiffAt ℝ 1 H u := contDiffAt_fst.prodMk hf.contDiffAt
  have hd := (hf.differentiable one_ne_zero u).hasFDerivAt
  have hj : Function.Injective (fderiv ℝ H u) := by
    have hD := (hasFDerivAt_fst (𝕜 := ℝ) (p := u)).prodMk hd
    rw [show fderiv ℝ H u = _ from hD.fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ he
    have hx : x = 0 := congrArg Prod.fst he
    subst x
    have hJ := (hasFDerivAt_const (𝕜 := ℝ) p (0 : E)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0 : E))
    have hc := hd.comp (0:E) hJ
    have hy : fderiv ℝ (F p) 0 y = 0 := by
      rw [show fderiv ℝ (F p) 0 = _ from hc.fderiv]
      exact congrArg Prod.snd he
    exact Prod.ext rfl (hi (hy.trans (map_zero _).symm))
  let e : (E × E) ≃L[ℝ] (E × E) :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ H u).toLinearMap hj).toContinuousLinearEquiv
  have he : HasFDerivAt H (e : (E × E) →L[ℝ] (E × E)) u :=
    (hh.differentiableAt one_ne_zero).hasFDerivAt
  have hs := hh.hasStrictFDerivAt' he one_ne_zero
  let g := hh.localInverse he one_ne_zero
  have hg : ContDiffAt ℝ 1 g (H u) := hh.to_localInverse he one_ne_zero
  obtain ⟨K,s,hmem,hL⟩ := hg.exists_lipschitzOnWith
  let a : E × E × E := (p,0,F p 0)
  have h₁ : Tendsto (fun z : E × E × E => (z.1,z.2.1)) (𝓝 a) (𝓝 u) :=
    (continuous_fst.prodMk continuous_snd.fst).continuousAt
  have h₂ : Tendsto (fun z : E × E × E => (z.1,z.2.2)) (𝓝 a) (𝓝 (H u)) :=
    (continuous_fst.prodMk continuous_snd.snd).continuousAt
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [h₁.eventually hs.eventually_left_inverse,
    h₂.eventually hs.eventually_right_inverse,h₂.eventually hmem,
    (hh.continuousAt.tendsto.comp h₁).eventually hmem] with z hl hr hy hx
  change g (H (z.1,z.2.1)) = (z.1,z.2.1) at hl
  change H (g (z.1,z.2.2)) = (z.1,z.2.2) at hr
  have hq : (g (z.1,z.2.2)).1 = z.1 := congrArg Prod.fst hr
  have hq' : F (g (z.1,z.2.2)).1 (g (z.1,z.2.2)).2 = z.2.2 := congrArg Prod.snd hr
  rw [hq] at hq'
  refine ⟨_,hq',?_⟩
  have hb := hL.dist_le_mul (z.1,z.2.2) hy (H (z.1,z.2.1)) hx
  rw [hl,Prod.dist_eq,show H (z.1,z.2.1) = (z.1,F z.1 z.2.1) by rfl,Prod.dist_eq,
    dist_self,max_eq_right dist_nonneg,dist_eq_norm z.2.2] at hb
  rw [← dist_eq_norm]
  exact (le_max_right _ _).trans (hb.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))

end Glass

