import Next.TiltChart

/-! §6.2. Since Γ' = -1/χ(b), the spatial derivative at fixed physical
time uses the tilted spatial derivative plus 1/χ(b) times the time derivative. -/
open Filter
open scoped Topology
namespace Glass

theorem tilt_back {γ b : ℝ} (hg : 1 < γ) {g : State → State} {y dt dx : State}
    (hp : Physical γ (g y)) (hd : ContDiffAt ℝ 1 g y)
    (hr : ∀ᶠ z in 𝓝 y, gammaFlux γ b (g z) = z)
    (he : dt + fderiv ℝ (flux γ ∘ g) y dx = 0) :
    fderiv ℝ g y dt + fderiv ℝ (flux γ) (g y)
      (fderiv ℝ g y (dx + (1/chi γ b) • dt)) = 0 := by
  have hD := (hd.differentiableAt one_ne_zero).hasFDerivAt
  have hG := ((gammaFlux_regular hg hp b).differentiableAt one_ne_zero).hasFDerivAt
  have hi := (hG.comp y hD).unique ((hasFDerivAt_id y).congr_of_eventuallyEq hr)
  have ht : fderiv ℝ (gammaFlux γ b) (g y) (fderiv ℝ g y dt) = dt :=
    DFunLike.congr_fun hi dt
  rw [gammaFlux_deriv hp] at ht
  have hx : fderiv ℝ (flux γ ∘ g) y dx =
      fderiv ℝ (flux γ) (g y) (fderiv ℝ g y dx) :=
    DFunLike.congr_fun ((flux_diff hp).hasFDerivAt.comp y hD).fderiv dx
  rw [map_add,map_smul,map_add,map_smul,← hx,add_comm (fderiv ℝ (flux γ ∘ g) y dx),
    ← add_assoc,ht]
  exact he

end Glass
