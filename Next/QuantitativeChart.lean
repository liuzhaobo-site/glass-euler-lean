import Next.TiltNear
import Next.LowerChart
import Next.ChartRegular
import Next.NearLower

open Metric Real Filter
open scoped Topology
namespace Glass
variable {γ b : ℝ}

theorem chart_bound_on {e : OpenPartialHomeomorph State State} {K : ℝ}
    (hK : 0 < K) {y : State} (hy : y ∈ e.target)
    (hf : ContDiffAt ℝ 1 e (e.symm y))
    (hi : Function.Injective (fderiv ℝ e (e.symm y)))
    (hl : ∀ w, ‖w‖ ≤ K * ‖fderiv ℝ e (e.symm y) w‖) :
    ContDiffAt ℝ 1 e.symm y ∧ ‖fderiv ℝ e.symm y‖ ≤ K := by
  have hs := chart_regular hy hf hi
  have he := e.right_inv hy
  have hh : ∀ᶠ z in 𝓝 y, e (e.symm z) = z := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact e.right_inv hz
  have ht : ‖fderiv ℝ e.symm (e (e.symm y))‖ ≤ K := by
    refine chart_norm hf (by rwa [he]) (by rwa [he]) (by rw [he]) hK.le hl
  rw [he] at ht
  exact ⟨hs,ht⟩

theorem gammaFlux_ball (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ ρ K a κ : ℝ, 0 < ρ ∧ 0 < K ∧ 0 < a ∧ 0 < κ ∧ ∀ {u : State} {b : ℝ},
    u ∈ closedBall p ρ → 0 < b → b ≤ 1 →
    1 / √(γ*pressure γ u/u 0) < (1-b/32)/chi γ b →
    ∃ e : OpenPartialHomeomorph State State, (∀ x, e x = gammaFlux γ b x) ∧
      e.source = ball u (2*(a*b)) ∧ closedBall (gammaFlux γ b u) (κ*b^2) ⊆ e.target ∧
      ∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y ∧
        ‖fderiv ℝ e.symm y‖ ≤ K/b := by
  obtain ⟨ρ,K,a,hρ,hK,ha,h⟩ := gammaFlux_near hg hp
  refine ⟨ρ,2*K,a,a/(2*K),hρ,by positivity,ha,by positivity,?_⟩
  intro u b hu hb hb' hgap
  obtain ⟨hi,hl,hd⟩ := h hu hb hb' hgap
  obtain ⟨e,he,hs,ht⟩ := lower_chart hK hb (mul_pos ha hb) hi hl (fun x hx =>
    ⟨(gammaFlux_regular hg (hd x hx).1 b).differentiableAt one_ne_zero,(hd x hx).2⟩)
  refine ⟨e,he,hs,?_,?_⟩
  · rw [show a/(2*K)*b^2 = b/(2*K)*(a*b) by ring]
    exact ht
  intro y hy
  have hy' := e.map_target hy
  rw [hs] at hy'
  obtain ⟨hphy,hvar⟩ := hd _ hy'
  obtain ⟨hinj,hbnd⟩ := near_lower hb hK hl hvar
  have heq : (e : State → State) = gammaFlux γ b := funext he
  refine ⟨hphy,chart_bound_on (by positivity) hy ?_ ?_ ?_⟩
  · rw [heq]
    exact gammaFlux_regular hg hphy b
  · rw [heq]
    exact hinj
  · rw [heq]
    exact hbnd

end Glass
