import Next.StartWedge
import Next.TiltPush

open Filter Set
open scoped Topology
namespace Glass.ForwardGrid

/-- For the first small wedge only a germ of a physical solution is needed. -/
theorem start_physical {γ b r : ℝ} {e : OpenPartialHomeomorph State State}
    {U : Tilt.Plane → State} {V : ℝ → State}
    (hg : 1 < γ) (he : ∀ x, e x = gammaFlux γ b x)
    (hr : ∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y)
    (hdr : r < 1/chi γ b)
    (hi : ∀ᶠ x in 𝓝 (1:ℝ), V x ∈ e.target ∧
      U (4+(1/chi γ b)*(1-x),x) = e.symm (V x))
    (hp : ∀ᶠ w in 𝓝 ((4,1) : Tilt.Plane), Tilt.SolvesAt γ U (w.2,w.1)) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ Z, evolves γ (1/chi γ b) r (4+τ) e.symm V Z := by
  let d := 1/chi γ b
  let Y := e ∘ U ∘ Tilt.unshift d
  refine start_wedge (Y := Y) hdr ?_ ?_
  · filter_upwards [hi] with x hx
    simp only [Y,Function.comp_apply,Tilt.unshift,zero_add,d,hx.2,e.right_inv hx.1]
  have h₀ : U (4,1) ∈ e.source := by
    obtain ⟨ha,hb⟩ := hi.self_of_nhds
    simp only [sub_self,mul_zero,add_zero] at hb
    rw [hb]
    exact e.map_target ha
  have hc : ContinuousAt U (4,1) := hp.self_of_nhds.1.continuousAt
  have hs : ∀ᶠ p in 𝓝 ((4,1) : Tilt.Plane), U p ∈ e.source := hc (e.open_source.mem_nhds h₀)
  have ht : Tendsto (Tilt.unshift d) (𝓝 ((0,1) : Tilt.Plane)) (𝓝 (4,1)) := by
    have h := (Tilt.unshift_diff d (0,1)).continuousAt.tendsto
    rwa [show Tilt.unshift d (0,1) = (4,1) by simp [Tilt.unshift]] at h
  filter_upwards [ht.eventually hp,ht.eventually hs] with w hw hmem
  let v := Tilt.unshift d w
  have he' := Tilt.push_tilted (p := (v.2,v.1)) hg he hr hmem hw
  change Tilt.TiltedAt γ e.symm Y (Tilt.shift d (Tilt.unshift d w)) at he'
  rwa [Tilt.shift_unshift] at he'

end Glass.ForwardGrid

