import Next.TiltPull

open Filter
open scoped Topology
namespace Glass.Tilt

/-- On the base the common trace fixes the spatial derivative, and the
tilted equation then fixes the time derivative. -/
theorem base_jet {γ : ℝ} {g : State → State} {Y Z : Plane → State} {x : ℝ}
    (hy : TiltedAt γ g Y (0,x)) (hz : TiltedAt γ g Z (0,x))
    (he : ∀ᶠ u in 𝓝 x, Y (0,u) = Z (0,u)) :
    fderiv ℝ Y (0,x) = fderiv ℝ Z (0,x) := by
  have hα : HasDerivAt (fun u : ℝ => ((0,u) : Plane)) (0,1) x :=
    (hasDerivAt_const x (0 : ℝ)).prodMk (hasDerivAt_id' x)
  have hY := hy.1.differentiableAt_one.hasFDerivAt.comp_hasDerivAt
    (f := fun u : ℝ => ((0,u) : Plane)) x hα
  have hZ := hz.1.differentiableAt_one.hasFDerivAt.comp_hasDerivAt
    (f := fun u : ℝ => ((0,u) : Plane)) x hα
  have hx : fderiv ℝ Y (0,x) (0,1) = fderiv ℝ Z (0,x) (0,1) :=
    hY.unique (hZ.congr_of_eventuallyEq he)
  have ht : fderiv ℝ Y (0,x) (1,0) = fderiv ℝ Z (0,x) (1,0) := by
    rw [eq_neg_of_add_eq_zero_left hy.2,eq_neg_of_add_eq_zero_left hz.2,
      hx,show Y (0,x) = Z (0,x) from he.self_of_nhds]
  apply ContinuousLinearMap.ext
  intro v
  rw [show v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) by ext <;> simp,
    map_add,map_add,map_smul,map_smul,map_smul,map_smul,ht,hx]

end Glass.Tilt
