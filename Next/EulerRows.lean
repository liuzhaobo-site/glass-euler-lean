import Next.FluxCube
import Next.TiltCompare

namespace Glass
variable {γ : ℝ}

theorem euler_rows (hg : 1 < γ) {u dt dx : State} (hp : Physical γ u)
    (he : dt + fderiv ℝ (flux γ) u dx = 0) :
    fderiv ℝ (entropy γ) u dt = 0 ∧
    fderiv ℝ (pressure γ) u dx = -(dt 1) ∧
    dx 1 = -fderiv ℝ (pressure γ) u dt / (γ*pressure γ u/u 0) := by
  have h := DFunLike.congr_fun (entropy_flux_zero hg hp) dx
  rw [ContinuousLinearMap.comp_apply, zero_apply] at h
  rw [eq_neg_of_add_eq_zero_left he, map_neg, h, neg_zero, map_neg, neg_neg]
  refine ⟨rfl, ?_, ?_⟩
  · change _ = -(-(fderiv ℝ (flux γ) u dx 1))
    rw [neg_neg, (flux_rows hp dx).2.1]
  · rw [← (flux_rows hp (fderiv ℝ (flux γ) u dx)).2.1, flux_square_one hp dx]
    have ht := hp.1
    have hP := hp.2
    have hγ : 0 < γ := zero_lt_one.trans hg
    field_simp

namespace Tilt
/-- U evaluated on (t,x), at the physical point p=(x,t). -/
def SolvesAt (γ : ℝ) (U : Plane → State) (p : Plane) : Prop :=
  ContDiffAt ℝ 1 U (p.2,p.1) ∧ Physical γ (U (p.2,p.1)) ∧
    fderiv ℝ U (p.2,p.1) (1,0) +
      fderiv ℝ (flux γ) (U (p.2,p.1)) (fderiv ℝ U (p.2,p.1) (0,1)) = 0

end Tilt
end Glass
