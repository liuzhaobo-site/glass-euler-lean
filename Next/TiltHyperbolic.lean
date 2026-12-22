import Next.TiltSpeeds
import Next.TiltChart

/-! §6.2. The characteristic directions in the tilted conserved variables. -/
open Filter Real
open scoped Topology
namespace Glass

theorem tilt_hyperbolic {γ b : ℝ} (hg : 1 < γ) {u : State} (hu : Physical γ u)
    (hc : chi γ b < √(γ*pressure γ u/u 0)) {g : State → State}
    (hd : ContDiffAt ℝ 1 g (gammaFlux γ b u))
    (hl : ∀ᶠ x in 𝓝 u, g (gammaFlux γ b x) = x) :
    let c := √(γ*pressure γ u/u 0)
    ∀ s : ℝ, s = -c ∨ s = 0 ∨ s = c →
      ∃ w : State, w ≠ 0 ∧ fderiv ℝ (flux γ ∘ g) (gammaFlux γ b u) w =
        (s/(1+s/chi γ b)) • w := by
  intro c s hs
  obtain ⟨v,hv,he⟩ := (characteristic_speeds hg hu s).mpr hs
  have hden : 1 + s / chi γ b ≠ 0 := by
    obtain ⟨hn,hp⟩ := tilt_speed_denominators (chi_pos hg b) hc
    rcases hs with rfl | rfl | rfl
    · exact hn.ne
    · simp
    · exact hp.ne'
  let G := gammaFlux γ b
  have hG : DifferentiableAt ℝ G u := (gammaFlux_regular hg hu b).differentiableAt one_ne_zero
  have hf : DifferentiableAt ℝ (flux γ) (g (G u)) := by
    rw [show g (G u) = u from hl.self_of_nhds]
    exact flux_diff hu
  have hfg := hf.comp (G u) (hd.differentiableAt one_ne_zero)
  have hEq : (flux γ ∘ g) ∘ G =ᶠ[𝓝 u] flux γ :=
    hl.mono fun _ hx => congrArg (flux γ) hx
  have hchain := (hfg.hasFDerivAt.comp u hG.hasFDerivAt).unique
    ((flux_diff hu).hasFDerivAt.congr_of_eventuallyEq hEq)
  refine ⟨fderiv ℝ G u v,?_,?_⟩
  · intro hz
    exact hv (gammaFlux_injective hg hu hc (hz.trans (map_zero _).symm))
  · exact (DFunLike.congr_fun hchain v).trans (tilt_eigen hu he hden)

end Glass
