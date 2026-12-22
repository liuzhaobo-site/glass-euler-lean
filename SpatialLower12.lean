import SpatialIntegrable12
import SpatialSide12
import WindowSum12
import RateRemainder12

/-! From the one-jump estimate to a full spatial slice, using a finite
cover of the test support and a BV translation estimate on its remainder. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff
namespace Glass.JumpSign12
variable {γ L ρ : ℝ} {p : State} {f : Profile} {ψ : ℝ → ℝ}

theorem spatial_lower (hg : 1 < γ) (hL : 0 < L) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Near L p ρ f)
    (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioo 0 L)
    (point : ∀ x ∈ Ioo 0 L, ∀ u ∈ closedBall p ρ, ∀ v ∈ closedBall p ρ,
      SpatialTrace L f x u v → ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0,
      -ε ≤ ∫ y in Ioo (x-h) x, ψ y * fderiv ℝ (entropy γ) (rightMean h f y)
        (h⁻¹ • (flux γ (f y) - flux γ (f (y+h))))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0,
      -ε ≤ ∫ y, ψ y * fderiv ℝ (entropy γ) (rightMean h f y)
        (h⁻¹ • (flux γ (f y) - flux γ (f (y+h)))) ∂dx (L-h) := by
  intro ε he
  obtain ⟨g,heq,ht⟩ := near_traces hr hb
  obtain ⟨C,hC,haway⟩ := rate_away hg hr hk hb hd.continuous
  let η := (ε/2) / (C*ρ)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨s,hsub,hcover⟩ := finite_windows hc hs ht hη
  have hp : ∀ x ∈ s, ∀ δ : ℝ, 0 < δ → ∀ᶠ h : ℝ in 𝓝[>] 0,
      -δ ≤ ∫ y in Ioo (x-h) x, spatialRate γ ψ f h y := by
    intro x hx
    obtain ⟨u,hu,v,hv,hg'⟩ := ht x (hsub x hx)
    exact point x (hsub x hx) u hu v hv (hg'.trace (hsub x hx) heq)
  have hw := windows_lower hsub (spatialRate γ ψ f) hp (half_pos he)
  have hl : ∀ᶠ h : ℝ in 𝓝[>] 0, h < L :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hL)
  filter_upwards [hw,hcover,hl,self_mem_nhdsWithin] with h hw hcover hl hh
  change 0 < h at hh
  have hi : Integrable (spatialRate γ ψ f h) (dx (L-h)) :=
    spatial_integrable hg hr hk hb hd.continuous hh hl
  obtain ⟨hinside,hlo⟩ := hw hi
  have htv : tv L f ≤ ENNReal.ofReal ρ := (le_add_left le_rfl).trans hb.2
  have hrem := rate_remainder hh hl hr (mul_pos hC hη).le htv
    (windows_measurable s h) hinside hi (haway η h hη hh hl g heq _ hcover)
  have hscale : C * η * ρ = ε/2 := by
    rw [mul_comm C η,mul_assoc]
    exact div_mul_cancel₀ _ (by positivity)
  exact le_trans (by rw [hscale]; linarith) hrem

end Glass.JumpSign12
