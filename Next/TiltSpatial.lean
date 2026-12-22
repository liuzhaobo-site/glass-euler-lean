import Next.TiltPressure
import Next.PressureVariation

open Set Real
namespace Glass.Tilt
variable {a b t T d r γ l k u : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ}

theorem spatial_variation (hg : 1 < γ) (hr : 0 < r) (hd : r < d)
    (hs : Antitone S)
    (he : ∀ z ≤ b, ∀ y ∈ Icc (t-d*(z-a)) (T-r*(z-a)),
      SmoothAt γ q v S (z,y) ∧ 1 / sound γ q S (z,y) < r)
    (hb : ∀ z ≤ b, t-d*(z-a) ≤ T-r*(z-a) →
      |deriv (fun y => exp (q (t-d*(y-a),y))) z| / sound γ q S (z,t-d*(z-a))
        ≤ deriv (fun y => v (t-d*(y-a),y)) z)
    (hr' : r ≤ 1) (hl : l ≤ k) (hk : k ≤ b)
    (hu : ∀ x ∈ Icc l k, u ∈ Icc (t-d*(x-a)) (T-r*(x-a))) :
    let P := fun y => exp (q (u,y))
    MonotoneOn P (Icc l k) ∧
      eVariationOn (fun y => v (u,y)) (Icc l k) ≤ ENNReal.ofReal (P k - P l) ∧
      eVariationOn P (Icc l k) ≤ ENNReal.ofReal (P k - P l) := by
  intro P
  have h (x) (hx : x ∈ Icc l k) := he x (hx.2.trans hk) u (hu x hx)
  have hP : DifferentiableOn ℝ P (Icc l k) := by
    intro x hx
    have hq : DifferentiableAt ℝ (fun y => q (u,y)) x :=
      (h x hx).1.1.1.comp x (f := fun y => (u,y)) (by fun_prop)
    exact hq.exp.differentiableWithinAt
  have hv : DifferentiableOn ℝ (fun y => v (u,y)) (Icc l k) := by
    intro x hx
    exact ((h x hx).1.1.2.1.comp x (f := fun y => (u,y)) (by fun_prop)).differentiableWithinAt
  apply pressure_variation hl hP.continuousOn hv.continuousOn (hP.mono Ioo_subset_Icc_self)
    (hv.mono Ioo_subset_Icc_self)
  intro x hx
  have hx' := Ioo_subset_Icc_self hx
  have hc : 0 < sound γ q S (x,u) := acousticC_pos hg _ _
  have h₁ : 1 ≤ sound γ q S (x,u) := by
    simpa using ((div_lt_iff₀ hc).mp ((h x hx').2.trans_le hr')).le
  exact (le_mul_of_one_le_left (abs_nonneg _) h₁).trans
    (pressure_sign hg hr hd hs he hb (hx'.2.trans hk) (hu x hx'))

end Glass.Tilt
