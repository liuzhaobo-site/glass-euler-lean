import Next.CommonJet
import Next.TiltPull
import Next.Unshift

open Set Filter
open scoped Topology
namespace Glass.Tilt

variable {γ b : ℝ} {e : OpenPartialHomeomorph State State}

private theorem chart_jet {d : ℝ} {p : Plane} {Y : Plane → State}
    (hg : 1 < γ) (he : ∀ x, e x = gammaFlux γ b x)
    (hm : Y (shift d p) ∈ e.target) (hc : ContinuousAt Y (shift d p))
    (hs : SolvesAt γ (e.symm ∘ Y ∘ shift d) (p.2,p.1)) :
    fderiv ℝ Y (shift d p) =
      ((fderiv ℝ e (e.symm (Y (shift d p)))).comp
        (fderiv ℝ (e.symm ∘ Y ∘ shift d) p)).comp (fderiv ℝ (unshift d) (shift d p)) := by
  let U := e.symm ∘ Y ∘ shift d
  have hE : DifferentiableAt ℝ e (U p) := by
    rw [show ⇑e = gammaFlux γ b from funext he]
    exact (gammaFlux_regular hg (show Physical γ (U p) from hs.2.1) b).differentiableAt_one
  have hU : DifferentiableAt ℝ U p := hs.1.differentiableAt_one
  have hd : HasFDerivAt (e ∘ U) ((fderiv ℝ e (U p)).comp (fderiv ℝ U p))
      (unshift d (shift d p)) := by
    rw [unshift_shift]
    exact hE.hasFDerivAt.comp p hU.hasFDerivAt
  have hi : Y =ᶠ[𝓝 (shift d p)] (e ∘ U) ∘ unshift d := by
    filter_upwards [hc.eventually (e.open_target.mem_nhds hm)] with z hz
    simp only [Function.comp_apply, U, shift_unshift, e.right_inv hz]
  exact ((hd.comp _ (unshift_diff d _).hasFDerivAt).congr_of_eventuallyEq hi).fderiv

/-- A shared trace on the sloping top determines the tilted derivatives.
Only the equation at points of the segment is required. -/
theorem common_tilted_jet {r T a c : ℝ} {Y Z : Plane → State}
    (hg : 1 < γ) (he : ∀ x, e x = gammaFlux γ b x)
    (hr : ∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y)
    (hac : a < c) (hpos : 0 < r)
    (h : ∀ x ∈ Icc a c,
      let w := shift (1/chi γ b) (T+r*(1-x),x)
      Y w = Z w ∧ Y w ∈ e.target ∧ TiltedAt γ e.symm Y w ∧ TiltedAt γ e.symm Z w ∧
      1 / EulerSound γ (e.symm (Y w)) < r) :
    ∀ x ∈ Icc a c,
      let w := shift (1/chi γ b) (T+r*(1-x),x)
      fderiv ℝ Y w = fderiv ℝ Z w := by
  let d := 1/chi γ b
  let U := e.symm ∘ Y ∘ shift d
  let W := e.symm ∘ Z ∘ shift d
  have ha (x) (hx : x ∈ Icc a c) :
      SolvesAt γ U (x,T+r*(1-x)) ∧ SolvesAt γ W (x,T+r*(1-x)) ∧
      1 / EulerSound γ (U (T+r*(1-x),x)) < r := by
    obtain ⟨hval,hm,hy,hz,hs⟩ := h x hx
    have hm' : Z (shift (1/chi γ b) (T+r*(1-x),x)) ∈ e.target := hval ▸ hm
    exact ⟨pull_back (p := (x,T+r*(1-x))) hg he hr hm hy,
      pull_back (p := (x,T+r*(1-x))) hg he hr hm' hz,hs⟩
  have hval (x) (hx : x ∈ Icc a c) : U (T+r*(1-x),x) = W (T+r*(1-x),x) :=
    congrArg e.symm (h x hx).1
  intro x hx w
  obtain ⟨heq,hm,hy,hz,_⟩ := h x hx
  obtain ⟨hu,hw,_⟩ := ha x hx
  have hjet := common_jet hac hpos hval ha hg x hx
  have h₁ := chart_jet (p := (T+r*(1-x),x)) (d := d) (Y := Y) hg he hm hy.1.continuousAt hu
  have hm' : Z (shift (1/chi γ b) (T+r*(1-x),x)) ∈ e.target := heq ▸ hm
  have h₂ := chart_jet (p := (T+r*(1-x),x)) (d := d) (Y := Z) hg he hm' hz.1.continuousAt hw
  refine h₁.trans ?_
  unfold U W at hjet
  rw [show Y (shift d (T+r*(1-x),x)) = Z (shift d (T+r*(1-x),x)) from heq, hjet]
  exact h₂.symm

end Glass.Tilt
