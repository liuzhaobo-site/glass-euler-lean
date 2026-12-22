import Next.TiltShift
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace Glass.Tilt

/-- Tilt relative to an arbitrary affine initial line t = b - a x. -/
def localTilt (a b : ℝ) (p : Plane) : Plane := (p.1 - (b-a*p.2),p.2)

theorem tilted_direction {a b u S : ℝ} {p : Plane} {Z : Plane → ℝ}
    (hz : DifferentiableAt ℝ Z (localTilt a b p)) (hn : a+u ≠ 0)
    (he : fderiv ℝ Z (localTilt a b p) (1,1/(a+u)) = 1/(a+u)*S) :
    HasDerivAt (fun y => Z (localTilt a b (p.1+u*(y-p.2),y))) S p.2 := by
  have ht : HasDerivAt (fun y => p.1 + u*(y-p.2) - (b-a*y)) (a+u) p.2 := by
    convert ((((hasDerivAt_id' p.2).sub_const p.2).const_mul u).const_add p.1).sub
      (((hasDerivAt_id' p.2).const_mul a).const_sub b) using 1
    ring
  let g : ℝ → Plane := fun y => localTilt a b (p.1+u*(y-p.2),y)
  have hg : HasDerivAt g (a+u,1) p.2 := ht.prodMk (hasDerivAt_id' p.2)
  have hgp : g p.2 = localTilt a b p := by simp [g]
  have he' : DifferentiableAt ℝ Z (g p.2) := by rwa [hgp]
  have h := he'.hasFDerivAt.comp_hasDerivAt p.2 hg
  have hd : ((a+u,1) : Plane) = (a+u) • ((1,1/(a+u)) : Plane) := by
    ext <;> simp [hn]
  rw [hgp,hd,map_smul,he,smul_eq_mul,← mul_assoc,mul_div_cancel₀ _ hn,one_mul] at h
  exact h

end Glass.Tilt

