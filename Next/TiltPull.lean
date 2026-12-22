import Next.EulerRows
import Next.TiltBack
import Next.TiltShift

/-! §6.2. Pull the smooth tilted equation back to the original conserved state. -/
open Filter
open scoped Topology
namespace Glass.Tilt

def TiltedAt (γ : ℝ) (g : State → State) (Y : Plane → State) (w : Plane) : Prop :=
  ContDiffAt ℝ 1 Y w ∧ fderiv ℝ Y w (1,0) +
    fderiv ℝ (flux γ ∘ g) (Y w) (fderiv ℝ Y w (0,1)) = 0

theorem pull_back {γ : ℝ} (hg : 1 < γ) {b : ℝ} {e : OpenPartialHomeomorph State State}
    (he : ∀ x, e x = gammaFlux γ b x)
    (hr : ∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y)
    {Y : Plane → State} {p : Plane}
    (hm : Y (shift (1/chi γ b) (p.2,p.1)) ∈ e.target)
    (hy : TiltedAt γ e.symm Y (shift (1/chi γ b) (p.2,p.1))) :
    SolvesAt γ (e.symm ∘ Y ∘ shift (1/chi γ b)) p := by
  let d := 1/chi γ b
  let z : Plane := (p.2,p.1)
  obtain ⟨hp,hd⟩ := hr _ hm
  have hi : ∀ᶠ y in 𝓝 (Y (shift d z)), gammaFlux γ b (e.symm y) = y := by
    filter_upwards [e.open_target.mem_nhds hm] with y hy'
    rw [← he, e.right_inv hy']
  have hs : ContDiffAt ℝ 1 (shift d) z := (shift_smooth d).contDiffAt.of_le (by decide)
  have hY : ContDiffAt ℝ 1 (Y ∘ shift d) z := hy.1.comp z hs
  refine ⟨hd.comp z hY,hp,?_⟩
  have h₁ := (hy.1.differentiableAt one_ne_zero).hasFDerivAt.comp z
    (hs.differentiableAt one_ne_zero).hasFDerivAt
  have h₂ := (hd.differentiableAt one_ne_zero).hasFDerivAt.comp z h₁
  rw [h₂.fderiv]
  simpa only [ContinuousLinearMap.comp_apply,Function.comp_apply,shift_time,shift_space,
    map_add,map_smul,d] using tilt_back hg hp hd hi hy.2

end Glass.Tilt
