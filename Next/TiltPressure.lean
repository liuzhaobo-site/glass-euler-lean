import Next.TiltDirect
import Next.TiltInitial

open Real Set
namespace Glass.Tilt

variable {a b t T d r γ x u : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ}

theorem AcousticAt.z_deriv (hg : 1 < γ) (he : AcousticAt γ q v S (x,u)) (i : Bool) :
    deriv (fun y => Z γ q v S i (x,y)) u =
    deriv (fun y => v (y,x)) u +
      orientation i * deriv (fun y => exp (q (y,x))) u / sound γ q S (x,u) := by
  have ht := (hasDerivAt_id' u).prodMk (hasDerivAt_const u x)
  have hq : HasDerivAt (fun y => q (y,x)) (fderiv ℝ q (u,x) (1,0)) u :=
    he.1.hasFDerivAt.comp_hasDerivAt u ht
  have hv : HasDerivAt (fun y => v (y,x)) (fderiv ℝ v (u,x) (1,0)) u :=
    he.2.1.hasFDerivAt.comp_hasDerivAt u ht
  change deriv (fun y => zInvariant γ (orientation i) (q (y,x)) (v (y,x)) (S x)) u = _
  rw [(zInvariant_deriv hg hq hv (orientation i) (S x)).deriv,hv.deriv,mul_div_assoc]
  rfl

theorem pressure_sign (hg : 1 < γ) (hr : 0 < r) (hd : r < d)
    (hs : Antitone S)
    (he : ∀ z ≤ b, ∀ y ∈ Icc (t-d*(z-a)) (T-r*(z-a)),
      SmoothAt γ q v S (z,y) ∧ 1 / sound γ q S (z,y) < r)
    (hb : ∀ z ≤ b, t-d*(z-a) ≤ T-r*(z-a) →
      |deriv (fun y => exp (q (t-d*(y-a),y))) z| / sound γ q S (z,t-d*(z-a))
        ≤ deriv (fun y => v (t-d*(y-a),y)) z)
    (hx : x ≤ b) (hu : u ∈ Icc (t-d*(x-a)) (T-r*(x-a))) :
    sound γ q S (x,u) * |deriv (fun y => v (u,y)) x| ≤ deriv (fun y => exp (q (u,y))) x := by
  have hb' (i) (z) (hz : z ≤ b) (h : t-d*(z-a) ≤ T-r*(z-a)) :=
    initial_sign hg (hr.trans hd) (he z hz _ (left_mem_Icc.mpr h)).1.1
      ((he z hz _ (left_mem_Icc.mpr h)).2.trans hd) (hb z hz h) i
  have hsign (i) : deriv (fun y => Z γ q v S i (x,y)) u ≤ 0 := by
    rcases (hu.1.trans hu.2).eq_or_lt with h|h
    · rw [← le_antisymm hu.1 (hu.2.trans h.ge)]
      exact hb' i x hx h.le
    have hc := compare_z (σ := 1) hg hr hd (le_refl 0) hs he
      (fun j z hz y hy heq => by
        subst y
        simpa using hb' j z hz hy.2)
    have hp : (x,u,u) ∈ slab a b t T d r := ⟨hx,hu.1,le_rfl,hu.2⟩
    simpa using slope_to_derivative (f := Z γ q v S i) (m := 0) (σ := 1) hp h
      ((he x hx u hu).1.1.z_time hg i).hasDerivAt (hc i)
  have h := (he x hx u hu).1.1
  have hp := hsign true
  have hm := hsign false
  rw [h.z_deriv hg] at hp hm
  apply space_pressure_bound (c := sound γ q S (x,u)) (acousticC_pos hg _ _)
    h.2.2.2.1 h.2.2.2.2
  · simpa [orientation] using hp
  · simpa [orientation,neg_div,sub_eq_add_neg] using hm

end Glass.Tilt
