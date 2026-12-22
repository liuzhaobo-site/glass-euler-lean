import Next.TiltHyperbolic
import Next.QuantitativeChart

open Real Set Filter Metric
open scoped Topology
namespace Glass
variable {γ b : ℝ} {u : State}

theorem tilt_not_sonic (hg : 1 < γ) (hu : Physical γ u)
    {g : State → State} (hd : ContDiffAt ℝ 1 g (gammaFlux γ b u))
    (hl : ∀ᶠ x in 𝓝 u, g (gammaFlux γ b x) = x) :
    √(γ*pressure γ u/u 0) ≠ chi γ b := by
  intro hc
  obtain ⟨v,hv,he⟩ := (characteristic_speeds hg hu (-chi γ b)).mpr (Or.inl (by rw [hc]))
  have hzero : fderiv ℝ (gammaFlux γ b) u v = 0 := by
    rw [gammaFlux_deriv hu,he,smul_smul,mul_neg,one_div,inv_mul_cancel₀ (chi_pos hg b).ne',
      neg_smul,one_smul,add_neg_cancel]
  have h₁ := (gammaFlux_regular hg hu b).differentiableAt one_ne_zero
  have h₂ := hd.differentiableAt one_ne_zero
  have hcomp := (h₂.hasFDerivAt.comp u h₁.hasFDerivAt).unique
    ((hasFDerivAt_id u).congr_of_eventuallyEq hl)
  have heq : fderiv ℝ g (gammaFlux γ b u) (fderiv ℝ (gammaFlux γ b) u v) = v :=
    DFunLike.congr_fun hcomp v
  rw [hzero,map_zero] at heq
  exact hv heq.symm

theorem tilt_chart_gap (hg : 1 < γ) {e : OpenPartialHomeomorph State State}
    (he : ∀ x, e x = gammaFlux γ b x)
    (hs : IsPreconnected e.source)
    (hreg : ∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y)
    (hu : u ∈ e.source) (hc : chi γ b < √(γ*pressure γ u/u 0)) :
    ∀ x ∈ e.source, chi γ b < √(γ*pressure γ x/x 0) := by
  have hp (x : State) (hx : x ∈ e.source) : Physical γ x := by
    simpa only [e.left_inv hx] using (hreg (e x) (e.map_source hx)).1
  let f := fun x : State => √(γ*pressure γ x/x 0)
  have hf : ContinuousOn f e.source := by
    intro x hx
    have hP := (pressure_diff (hp x hx)).continuousAt
    have hτ : ContinuousAt (fun z : State => z 0) x :=
      (EuclideanSpace.proj 0 : State →L[ℝ] ℝ).continuous.continuousAt
    exact (((continuousAt_const.mul hP).div hτ (hp x hx).1.ne').sqrt).continuousWithinAt
  intro x hx
  by_contra! hn
  obtain ⟨z,hz,heq⟩ := hs.intermediate_value hx hu hf (show chi γ b ∈ Icc (f x) (f u)
    from ⟨hn,hc.le⟩)
  have hd := (hreg (e z) (e.map_source hz)).2
  rw [he z] at hd
  refine tilt_not_sonic hg (hp z hz) hd ?_ heq
  filter_upwards [e.open_source.mem_nhds hz] with y hy
  rw [← he y]
  exact e.left_inv hy

end Glass
