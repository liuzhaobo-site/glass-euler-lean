import Next.TiltPull
import Next.Unshift

/-! §6.2. The physical conservation law gives the tilted equation on
the source of the conserved-variable chart. -/
open Filter
open scoped Topology
namespace Glass.Tilt

private theorem push_directions (d : ℝ) (z : Plane) :
    fderiv ℝ (unshift d) (shift d z) (1,0) = (1,0) ∧
    fderiv ℝ (unshift d) (shift d z) (0,1) = (0,1) - d • ((1,0) : Plane) := by
  have h := ((unshift_diff d (shift d z)).hasFDerivAt.comp z
    ((shift_smooth d).differentiable (by simp) z).hasFDerivAt).unique
      ((hasFDerivAt_id z).congr_of_eventuallyEq (Eventually.of_forall (unshift_shift d)))
  have hi (v : Plane) :
      fderiv ℝ (unshift d) (shift d z) (fderiv ℝ (shift d) z v) = v :=
    DFunLike.congr_fun h v
  have ht := hi (1,0)
  rw [shift_time] at ht
  refine ⟨ht,eq_sub_of_add_eq ?_⟩
  simpa only [shift_space,map_add,map_smul,ht] using hi (0,1)

theorem push_tilted {γ b : ℝ} {e : OpenPartialHomeomorph State State}
    {U : Plane → State} {p : Plane} (hg : 1 < γ)
    (he : ∀ x, e x = gammaFlux γ b x)
    (hr : ∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y)
    (hm : U (p.2,p.1) ∈ e.source) (hu : SolvesAt γ U p) :
    TiltedAt γ e.symm (e ∘ U ∘ unshift (1/chi γ b)) (shift (1/chi γ b) (p.2,p.1)) := by
  let d := 1/chi γ b
  let z : Plane := (p.2,p.1)
  have heq : ⇑e = gammaFlux γ b := funext he
  have hE : ContDiffAt ℝ 1 e (U z) := by
    rw [heq]
    exact gammaFlux_regular hg hu.2.1 b
  have hde := hE.differentiableAt one_ne_zero
  obtain ⟨hp,hs⟩ := hr _ (e.map_source hm)
  have hf : DifferentiableAt ℝ (flux γ ∘ e.symm) (e (U z)) :=
    (flux_diff hp).comp _ (hs.differentiableAt one_ne_zero)
  have hi : (flux γ ∘ e.symm) ∘ e =ᶠ[𝓝 (U z)] flux γ := by
    filter_upwards [e.open_source.mem_nhds hm] with x hx
    simp only [Function.comp_apply,e.left_inv hx]
  have hF (w : State) : fderiv ℝ (flux γ ∘ e.symm) (e (U z)) (fderiv ℝ e (U z) w) =
      fderiv ℝ (flux γ) (U z) w :=
    DFunLike.congr_fun ((hf.hasFDerivAt.comp (U z) hde.hasFDerivAt).unique
      ((flux_diff hu.2.1).hasFDerivAt.congr_of_eventuallyEq hi)) w
  have hY : ContDiffAt ℝ 1 (e ∘ U) (unshift d (shift d z)) := by
    rw [unshift_shift]
    exact hE.comp z hu.1
  have hS : ContDiffAt ℝ 1 (unshift d) (shift d z) := by
    unfold unshift
    fun_prop
  change TiltedAt γ e.symm ((e ∘ U) ∘ unshift d) (shift d z)
  refine ⟨hY.comp _ hS,?_⟩
  obtain ⟨ht,hx⟩ := push_directions d z
  rw [fderiv_comp _ (hY.differentiableAt one_ne_zero) (unshift_diff d (shift d z)),
    Function.comp_apply,unshift_shift,Function.comp_apply,
    fderiv_comp z hde (hu.1.differentiableAt one_ne_zero)]
  simp only [ContinuousLinearMap.comp_apply,ht,hx]
  rw [hF,heq,gammaFlux_deriv hu.2.1,map_sub,map_smul,map_sub,map_smul]
  have hsol : fderiv ℝ U z (1,0) + fderiv ℝ (flux γ) (U z) (fderiv ℝ U z (0,1)) = 0 :=
    hu.2.2
  dsimp only [d]
  exact (show _ = fderiv ℝ U z (1,0) + fderiv ℝ (flux γ) (U z) (fderiv ℝ U z (0,1))
    by abel).trans hsol

end Glass.Tilt
