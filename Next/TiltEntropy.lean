import Next.EulerRows
import Paper.Sections.RelativeFlux
import Mathlib.Analysis.Calculus.MeanValue

/-! §6.2. At each fixed material coordinate, the entropy of a smooth
physical solution is constant along any closed time interval. -/
open Set
namespace Glass.Tilt

theorem entropy_slice {γ : ℝ} (hg : 1 < γ) {U : Plane → State} {x l t : ℝ}
    (hlt : l ≤ t) (h : ∀ y ∈ Icc l t, SolvesAt γ U (x,y)) :
    entropy γ (U (t,x)) = entropy γ (U (l,x)) := by
  have hd (y : ℝ) (hy : y ∈ Icc l t) :
      HasDerivAt (fun s => entropy γ (U (s,x))) 0 y := by
    obtain ⟨hu,hp,he⟩ := h y hy
    have ht : HasDerivAt (fun s => U (s,x)) (fderiv ℝ U (y,x) (1,0)) y :=
      (hu.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_id' y).prodMk (hasDerivAt_const y x))
    have hs : DifferentiableAt ℝ (entropy γ) (U (y,x)) :=
      ((entropy_smooth hg).contDiffAt ((physical_open hg).mem_nhds hp)).differentiableAt
        (by simp)
    have hc := hs.hasFDerivAt.comp_hasDerivAt y ht
    rw [← (euler_rows hg hp he).1]
    exact hc
  exact constant_of_has_deriv_right_zero
    (f := fun s => entropy γ (U (s,x)))
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (Ico_subset_Icc_self hy)).hasDerivWithinAt)
    t (right_mem_Icc.mpr hlt)

end Glass.Tilt
