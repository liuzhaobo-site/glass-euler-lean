import Next.InitialLower
import Next.TimeRows

open Real Set
namespace Glass.Tilt
variable {γ d r t T x u B : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ}

theorem direct_bounds (hg : 1 < γ) (hr : 0 < r) (hd : r < d) (hB : 0 ≤ B)
    (hs : Antitone S)
    (he : ∀ z ≤ 1, ∀ y ∈ Icc (t-d*(z-1)) (T-r*(z-1)),
      SmoothAt γ q v S (z,y) ∧ 1 / sound γ q S (z,y) < r)
    (hb : ∀ z ≤ 1, t-d*(z-1) ≤ T-r*(z-1) →
      |deriv (fun y => exp (q (t-d*(y-1),y))) z| / sound γ q S (z,t-d*(z-1))
        ≤ deriv (fun y => v (t-d*(y-1),y)) z ∧
      deriv (fun y => v (t-d*(y-1),y)) z ≤ B)
    (hx : x ≤ 1) (hu : u ∈ Icc (t-d*(x-1)) (T-r*(x-1))) :
    let A := 2*B/(d-r)
    (∀ i, deriv (fun y => Z γ q v S i (x,y)) u ∈ Icc (-A) 0) ∧
    |deriv (fun y => v (y,x)) u| ≤ A ∧
    |deriv (fun y => exp (q (y,x))) u| ≤ A * sound γ q S (x,u) ∧
    |deriv (fun y => exp (q (u,y))) x| ≤ A ∧
    |deriv (fun y => v (u,y)) x| ≤ A / sound γ q S (x,u) := by
  intro A
  have hA : 0 ≤ A := div_nonneg (by positivity) (sub_nonneg.mpr hd.le)
  have hi : ∀ i, deriv (fun y => Z γ q v S i (x,y)) u ∈ Icc (-A) 0 := by
    intro i
    refine direct_interval hg hr hd (neg_nonpos.mpr hA) hs he ?_ i x hx u hu
    intro j z hz h
    obtain ⟨hsign,hb'⟩ := hb z hz h
    obtain ⟨he',hc⟩ := he z hz _ (left_mem_Icc.mpr h)
    rw [show -A = -(2*B)/(d-r) by rw [neg_div]]
    exact initial_lower (a := 1) (t := t) hg (hr.trans hd) he'.1 (hc.trans hd)
      hsign hc hd hb' j
  exact ⟨hi,(he x hx u hu).1.1.time_bounds hg hi⟩

end Glass.Tilt
