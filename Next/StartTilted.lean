import Next.StartPhysical
import Next.ChartDataLine
import Next.GasGerm

open Filter Set
open scoped Topology ContDiff
namespace Glass.ForwardGrid

theorem start_tilted {γ b r : ℝ} {e : OpenPartialHomeomorph State State} {V : ℝ → State}
    (hg : 1 < γ) (he : ∀ x, e x = gammaFlux γ b x)
    (hr : ∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y)
    (hdr : r < 1/chi γ b)
    (hV : ContDiff ℝ ∞ V)
    (hv : ∀ x, V x ∈ e.target ∧ ContDiffAt ℝ ∞ (flux γ ∘ e.symm) (V x))
    (hc : ∀ x, 1 / EulerSound γ (e.symm (V x)) < 1/chi γ b) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ Z, evolves γ (1/chi γ b) r (4+τ) e.symm V Z := by
  let d := 1/chi γ b
  obtain ⟨q,v,S,hq,hv',hs,hgas⟩ := Tilt.chart_data hg he hr hV hv
  have hc' (x : ℝ) : 1/acousticC γ (q x) (S x) < d := by
    rw [(hgas x).2]
    exact hc x
  obtain ⟨U,hi,hp⟩ := Tilt.gas_germ hg hq hv' hs hc' (4+d)
  rw [add_sub_cancel_right] at hp
  refine start_physical (U := U) hg he hr hdr ?_ hp
  filter_upwards [hi] with x hx
  refine ⟨(hv x).1,?_⟩
  rw [show 4+(1/chi γ b)*(1-x) = 4+d-d*x by unfold d; ring,hx,(hgas x).1]

end Glass.ForwardGrid

