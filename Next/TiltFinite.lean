import Next.TiltPropagate
import Next.TiltStrip

open Set
namespace Glass.Tilt

/-- It suffices to have the solution for times from Γ to Γ+4
on a finite interval (whose length may depend on the speed gap). -/
theorem finite_terminal {γ r d q₀ v₀ : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ}
    (hg : 1 < γ) (hr : 0 < r) (hrd : r < d) (hd : d ≤ 1)
    (hs : Antitone S)
    (he : ∀ x ∈ Icc (1-4/(d-r)) (1:ℝ), ∀ u ∈ Icc (4+d*(1-x)) (8+d*(1-x)),
      AcousticAt γ q v S (x,u) ∧ 1 / sound γ q S (x,u) < r)
    (hb : ∀ x ≤ (-1/4:ℝ), q (4+d*(1-x),x) = q₀ ∧ v (4+d*(1-x),x) = v₀) :
    ∀ x ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (4+d*(1+1/4)+x+1/4) 8,
      q (u,x) = q₀ ∧ v (u,x) = v₀ := by
  let t := 4+d*(1+1/4)
  let T := 8+r*(1+1/4)
  let K := fan (-1/4) 1 t T d r
  have heq (y : ℝ) : t-d*(y-(-1/4)) = 4+d*(1-y) := by unfold t; ring
  have hcut (y : ℝ) : T-r*(y-(-1/4)) = 8+r*(1-y) := by unfold T; ring
  have hsol (p : Plane) (hp : p ∈ K) : AcousticAt γ q v S p ∧ 1 / sound γ q S p < r := by
    obtain ⟨hx,hlo,_,hhi⟩ := hp
    rw [heq] at hlo
    rw [hcut] at hhi
    have hl : 1-p.1 ≤ 4/(d-r) := (le_div_iff₀ (sub_pos.mpr hrd)).mpr
      (by linarith only [hlo,hhi])
    have hu := mul_le_mul_of_nonneg_right hrd.le (sub_nonneg.mpr hx)
    exact he _ ⟨by linarith only [hl],hx⟩ _ ⟨hlo,by linarith only [hhi,hu]⟩
  intro x hx u hu
  have hx' : (x,u) ∈ K := by
    refine ⟨hx.2,?_,?_,?_⟩
    · change t-d*(x-(-1/4)) ≤ u
      rw [heq]
      linarith only [hu.1,hx.1,mul_nonneg (hr.trans hrd).le hx.1,hr.trans hrd]
    · change t+(x-(-1/4)) ≤ u
      unfold t
      linarith only [hu.1]
    · change u ≤ T-r*(x-(-1/4))
      rw [hcut]
      exact hu.2.trans (le_add_of_nonneg_right (mul_nonneg hr.le (sub_nonneg.mpr hx.2)))
  exact propagate hg hr (hrd.le.trans hd) hrd hs
    (fun p hp => (hsol p hp).1) (fun p hp => (hsol p hp).2)
    (fun y hy => by rw [heq]; exact hb y hy) (x,u) hx'

end Glass.Tilt
