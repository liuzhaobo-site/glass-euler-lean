import Next.WedgeRange
import Next.WedgeUnique
import Next.Unshift

open Set
namespace Glass.ForwardGrid

theorem wedge_chain {T d r L A : ℝ} (hT : 4 < T) (hd : r < d)
    {Y : Tilt.Plane → State} {f : Tilt.Plane → (ℝ × ℝ) × ℝ}
    {g : (ℝ × ℝ) × ℝ → State}
    (he : ∀ p ∈ Tilt.strip 1 1 4 T d r, g (f (p.2,p.1)) = Y (Tilt.shift d (p.2,p.1)))
    {p : Tilt.Plane} (hp : p ∈ Tilt.strip 1 1 4 T d r)
    (hY : DifferentiableAt ℝ Y (Tilt.shift d (p.2,p.1)))
    (hf : DifferentiableAt ℝ f (p.2,p.1)) (hg : DifferentiableAt ℝ g (f (p.2,p.1)))
    (hL : ‖fderiv ℝ g (f (p.2,p.1))‖ ≤ L)
    (hA : ‖fderiv ℝ f (p.2,p.1)‖ ≤ A) :
    ‖fderiv ℝ Y (Tilt.shift d (p.2,p.1))‖ ≤ L*A*(1+|d|) := by
  let z : Tilt.Plane := (p.2,p.1)
  let w := Tilt.shift d z
  have hw : w ∈ wedge T d r := in_wedge hp
  have hu := wedge_unique hT hd w hw
  have heq : EqOn Y ((g ∘ f) ∘ Tilt.unshift d) (wedge T d r) := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := wedge_preimage hx
    rw [Function.comp_apply,Tilt.unshift_shift]
    exact (he q hq).symm
  have hcomp : DifferentiableAt ℝ (g ∘ f) (Tilt.unshift d w) := by
    rw [show Tilt.unshift d w = z from Tilt.unshift_shift d z]
    exact hg.comp z hf
  have hd' := Tilt.unshift_diff d w
  change ‖fderiv ℝ Y w‖ ≤ _
  rw [← fderivWithin_eq_fderiv hu hY,fderivWithin_congr' heq hw,
    fderivWithin_eq_fderiv hu (hcomp.comp w hd'),fderiv_comp w hcomp hd',
    show Tilt.unshift d w = z from Tilt.unshift_shift d z,fderiv_comp z hg hf]
  have hL' := (norm_nonneg _).trans hL
  have hA' := (norm_nonneg _).trans hA
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hL hA (norm_nonneg _) hL')) (Tilt.unshift_norm d w)
      (norm_nonneg _) (mul_nonneg hL' hA'))

end Glass.ForwardGrid
