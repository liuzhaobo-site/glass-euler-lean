import Next.ChartInvariant
import Next.BaseJet

open Filter Real
open scoped Topology
namespace Glass.Tilt

variable {γ d r x : ℝ} {S : ℝ → ℝ} {z : Bool → Plane → ℝ}
  {e : OpenPartialHomeomorph State State} {p : Plane} {Y : Plane → State}

theorem chart_decode_inv (hg : 1 < γ) (hv : validArgs γ r S true (pointArgs z true p))
    (ha : decode γ S (pointArgs z true p) ∈ e.source) (i : Bool) :
    chartInv γ e.symm i (e (decode γ S (pointArgs z true p))) = z i p := by
  have hgap : z false p < z true p := hv.1
  obtain ⟨hp,hm⟩ := gapCoordinates (S := S p.2) hg hgap
  rw [chartInv,e.left_inv ha,decode,gasState_pressure hg,log_exp,gasState_entropy hg]
  cases i
  · exact hm
  · exact hp

/-- Trace equality and both tilted equations identify the full first derivatives
of the recovered Riemann invariants at the base. -/
theorem decode_jet (hg : 1 < γ)
    (hr : ∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y)
    (hy : TiltedAt γ e.symm Y (0,x))
    (hz : TiltedAt γ e.symm (fun p => e (decode γ S (pointArgs z true p))) (0,x))
    (he : ∀ᶠ t in 𝓝 x, e (decode γ S (pointArgs z true (0,t))) = Y (0,t))
    (hs : ∀ᶠ p in 𝓝 ((0,x) : Plane), restartSafe γ d r S e.source true (pointArgs z true p))
    (i : Bool) :
    z i (0,x) = chartInv γ e.symm i (Y (0,x)) ∧
    fderiv ℝ (z i) (0,x) = fderiv ℝ (chartInv γ e.symm i ∘ Y) (0,x) := by
  let Z : Plane → State := fun p => e (decode γ S (pointArgs z true p))
  change TiltedAt γ e.symm Z (0,x) at hz
  have h₀ : Z (0,x) = Y (0,x) := he.self_of_nhds
  have hm : Z (0,x) ∈ e.target := e.map_source (hs.self_of_nhds.2.2 rfl)
  have hi : z i =ᶠ[𝓝 ((0,x) : Plane)] (chartInv γ e.symm i ∘ Z) := by
    filter_upwards [hs] with q hq
    exact (chart_decode_inv (e := e) hg hq.1 (hq.2.2 rfl) i).symm
  have hc := (chartInv_reg hg (hr _ hm).1 (hr _ hm).2 i).differentiableAt_one
  have hc' : DifferentiableAt ℝ (chartInv γ e.symm i) (Y (0,x)) := h₀ ▸ hc
  have hd := base_jet hz hy he
  refine ⟨hi.eq_of_nhds.trans (congrArg (chartInv γ e.symm i) h₀),?_⟩
  rw [hi.fderiv_eq, fderiv_comp _ hc hz.1.differentiableAt_one,
    fderiv_comp _ hc' hy.1.differentiableAt_one,h₀,hd]

end Glass.Tilt
