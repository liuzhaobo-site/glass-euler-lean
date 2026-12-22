import Paper.Sections.ReconstructionStable
import Paper.Sections.SpatialTrial

/-! Stability and joint continuity of reconstructed matrix profiles in §7. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Matrix.Norms.Operator Topology

namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ : ℝ}

/-- Only the first spatial generator needs the smallness estimate. -/
theorem Reconstructed.stable {D E : ℝ} {R S : ℝ → GasMatrix} {A B : GasMatrix}
    {u v : Profile} (hu : Reconstructed γ R A D u) (hv : Reconstructed γ S B E v)
    (hr : Continuous R) (hs : Continuous S) (hi : Integrable R) (hj : Integrable S)
    (hδ : (∫ y, ‖R y‖) ≤ 1/2) (x : ℝ) :
    ‖stateMatrix γ (u x) - stateMatrix γ (v x)‖ ≤
      2 * (‖A - B‖ + (E + ‖B‖) * ∫ y, ‖R y - S y‖) := by
  have hb (t : ℝ) : ‖stateMatrix γ (v t)‖ ≤ E + ‖B‖ :=
    (norm_le_norm_sub_add _ B).trans (add_le_add (hv.bound t) le_rfl)
  exact reconstruction_stable hu.slice.1 hv.slice.1 hr hs hi hj hδ hb hu.slice.2 hv.slice.2 x

variable {P : Type*} [TopologicalSpace P] {R : P → ℝ → GasMatrix}
    {A : P → GasMatrix} {D : P → ℝ} {u : P → Profile}

/-- Compare the varying profile to the fixed profile at the limit parameter,
both evaluated at the varying spatial point. This only uses the bound at
the limit parameter, so the bounds need not vary continuously. -/
theorem reconstructed_continuousOn {s : Set P}
    (hu : ∀ p ∈ s, Reconstructed γ (R p) (A p) (D p) (u p))
    (hr : ∀ p ∈ s, Continuous (R p)) (hi : ∀ p ∈ s, Integrable (R p))
    (hδ : ∀ p ∈ s, (∫ y, ‖R p y‖) ≤ 1/2) (ha : ContinuousOn A s)
    (hL : ∀ p ∈ s, Tendsto (fun q => ∫ y, ‖R q y - R p y‖) (𝓝[s] p) (𝓝 0)) :
    ContinuousOn (fun z : P × ℝ => stateMatrix γ (u z.1 z.2)) (s ×ˢ univ) := by
  rintro ⟨p,x⟩ hp
  let l := 𝓝[s ×ˢ (univ : Set ℝ)] (p,x)
  have hp' : p ∈ s := hp.1
  have hmem : ∀ᶠ z in l, z.1 ∈ s := by
    have hh : ∀ᶠ z in l, z ∈ s ×ˢ (univ : Set ℝ) := eventually_mem_nhdsWithin
    exact hh.mono fun _ h => h.1
  have hf : Tendsto (fun z : P × ℝ => z.1) l (𝓝[s] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousWithinAt,hmem⟩
  have hx : Tendsto (fun z : P × ℝ => z.2) l (𝓝 x) := continuous_snd.continuousWithinAt
  have ha' : Tendsto (fun z : P × ℝ => ‖A z.1 - A p‖) l (𝓝 0) := by
    simpa only [sub_self,norm_zero,Function.comp_def] using
      (((ha p hp').tendsto.comp hf).sub_const (A p)).norm
  have hi' : Tendsto (fun z : P × ℝ => ∫ y, ‖R z.1 y - R p y‖) l (𝓝 0) :=
    (hL p hp').comp hf
  have hz : Tendsto (fun z : P × ℝ => stateMatrix γ (u p z.2)) l
      (𝓝 (stateMatrix γ (u p x))) := ((hu p hp').slice.1 x).continuousAt.tendsto.comp hx
  have hb : Tendsto (fun z : P × ℝ => 2 * (‖A z.1 - A p‖ +
      (D p + ‖A p‖) * ∫ y, ‖R z.1 y - R p y‖)) l (𝓝 0) := by
    simpa only [mul_zero,add_zero] using
      (ha'.add (hi'.const_mul (D p + ‖A p‖))).const_mul (2 : ℝ)
  have diff : Tendsto (fun z : P × ℝ =>
      stateMatrix γ (u z.1 z.2) - stateMatrix γ (u p z.2)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [hmem] with z h
    exact (hu z.1 h).stable (hu p hp') (hr z.1 h) (hr p hp') (hi z.1 h) (hi p hp')
      (hδ z.1 h) z.2
  change Tendsto (fun z : P × ℝ => stateMatrix γ (u z.1 z.2)) l (𝓝 (stateMatrix γ (u p x)))
  simpa only [sub_add_cancel,zero_add] using diff.add hz

theorem reconstructed_continuous
    (hu : ∀ p, Reconstructed γ (R p) (A p) (D p) (u p))
    (hr : ∀ p, Continuous (R p)) (hi : ∀ p, Integrable (R p))
    (hδ : ∀ p, (∫ y, ‖R p y‖) ≤ 1/2) (ha : Continuous A)
    (hL : ∀ p, Tendsto (fun q => ∫ y, ‖R q y - R p y‖) (𝓝 p) (𝓝 0)) :
    Continuous (fun z : P × ℝ => stateMatrix γ (u z.1 z.2)) := by
  apply continuousOn_univ.mp
  simpa only [univ_prod_univ] using
    reconstructed_continuousOn (s := univ) (R := R) (A := A) (D := D) (u := u) (γ := γ)
      (fun p _ => hu p) (fun p _ => hr p) (fun p _ => hi p) (fun p _ => hδ p)
      ha.continuousOn (fun p _ => by simpa only [nhdsWithin_univ] using hL p)

end Glass
