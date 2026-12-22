import Next.TiltNotSonic

open Real Metric Set Filter
open scoped Topology ContDiff
namespace Glass

noncomputable def EulerSound (γ : ℝ) (u : State) := √(γ*pressure γ u/u 0)

def TiltStrict (γ b : ℝ) (g : State → State) (y : State) : Prop :=
  let c := EulerSound γ (g y)
  chi γ b < c ∧ 0 < c/(1+c/chi γ b) ∧
    c/(1+c/chi γ b) < (-c)/(1+(-c)/chi γ b) ∧
    ∀ s : ℝ, s = -c ∨ s = 0 ∨ s = c →
      ∃ w : State, w ≠ 0 ∧ fderiv ℝ (flux γ ∘ g) y w = (s/(1+s/chi γ b)) • w

variable {γ b : ℝ} {e : OpenPartialHomeomorph State State}

theorem strict_on_target (hg : 1 < γ) (he : ∀ x, e x = gammaFlux γ b x)
    (hreg : ∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y)
    {y₀ : State} {r : ℝ} (hr : 0 < r) (hs : closedBall y₀ r ⊆ e.target)
    (hc : chi γ b < EulerSound γ (e.symm y₀)) :
    ∀ y ∈ closedBall y₀ r, TiltStrict γ b e.symm y := by
  let B := closedBall y₀ r
  have hleft (x : State) (hx : x ∈ e.source) :
      ∀ᶠ z in 𝓝 x, e.symm (gammaFlux γ b z) = z := by
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    rw [← he z]
    exact e.left_inv hz
  have hp (y : State) (hy : y ∈ B) := (hreg y (hs hy)).1
  have heq (y : State) (hy : y ∈ B) : gammaFlux γ b (e.symm y) = y := by
    rw [← he]
    exact e.right_inv (hs hy)
  have hdiff (y : State) (hy : y ∈ B) :
      ContDiffAt ℝ 1 e.symm (gammaFlux γ b (e.symm y)) := by
    rw [heq y hy]
    exact (hreg y (hs hy)).2
  have hcont : ContinuousOn (fun y => EulerSound γ (e.symm y)) B := by
    intro y hy
    have hP := (pressure_diff (hp y hy)).continuousAt
    have hτ : ContinuousAt (fun z : State => z 0) (e.symm y) :=
      (EuclideanSpace.proj 0 : State →L[ℝ] ℝ).continuous.continuousAt
    have hw : ContinuousAt (EulerSound γ) (e.symm y) :=
      ((continuousAt_const.mul hP).div hτ (hp y hy).1.ne').sqrt
    exact (hw.comp (hreg y (hs hy)).2.continuousAt).continuousWithinAt
  intro y hy
  have hspeed : chi γ b < EulerSound γ (e.symm y) := by
    by_contra! hn
    obtain ⟨z,hz,hez⟩ := (convex_closedBall y₀ r).isPreconnected.intermediate_value hy
      (mem_closedBall_self hr.le) hcont (show chi γ b ∈
        Icc (EulerSound γ (e.symm y)) (EulerSound γ (e.symm y₀)) from ⟨hn,hc.le⟩)
    exact tilt_not_sonic hg (hp z hz) (hdiff z hz) (hleft _ (e.map_target (hs hz))) hez
  obtain ⟨_,h₁,h₂⟩ := tilt_speed_order (chi_pos hg b) hspeed
  refine ⟨hspeed,h₁,h₂,?_⟩
  have hh := tilt_hyperbolic hg (hp y hy) hspeed (hdiff y hy)
    (hleft _ (e.map_target (hs hy)))
  rw [heq y hy] at hh
  exact hh

end Glass
