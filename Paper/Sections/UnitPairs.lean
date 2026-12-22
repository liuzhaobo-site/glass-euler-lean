import Paper.Sections.Units
import Paper.Sections.RelativeFlux

/-! Pullback of every smooth convex entropy pair by (4.1). -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace Glass
variable {γ a b : ℝ} {u : State}

theorem unit_smooth (a b z : ℝ) : ContDiff ℝ ∞ (unitMap a b z) := by
  rw [show unitMap a b z = fun x => unitLinear a b z x + triple 0 z (z^2/2)
      from funext (unit_affine a b z)]
  exact (unitLinear a b z).contDiff.add contDiff_const

theorem unit_deriv (a b z : ℝ) (u : State) :
    HasFDerivAt (unitMap a b z) (unitLinear a b z) u := by
  rw [show unitMap a b z = fun x => unitLinear a b z x + triple 0 z (z^2/2)
      from funext (unit_affine a b z)]
  exact (unitLinear a b z).hasFDerivAt.add_const _

theorem unit_combo (a b z : ℝ) (u v : State) {r s : ℝ} (hrs : r+s=1) :
    unitMap a b z (r • u + s • v) = r • unitMap a b z u + s • unitMap a b z v := by
  simp only [unit_affine, map_add, map_smul, smul_add]
  rw [add_add_add_comm (r • unitLinear a b z u), ← add_smul, hrs, one_smul]

theorem unit_flux_deriv (ha : 0 < a) (hb : 0 < b) (hu : Physical γ u) (z : ℝ) :
    unitTime a b • ((fderiv ℝ (flux γ) (unitMap a b z u)).comp (unitLinear a b z)) =
    (unitLinear a b z).comp (fderiv ℝ (flux γ) u) := by
  have hv := (unit_physical ha hb γ z u).mpr hu
  have hl := (((flux_diff hv).hasFDerivAt.comp u (unit_deriv a b z u)).sub_const
    (triple (-z) 0 0)).const_smul (unitTime a b)
  have hr := (unitLinear a b z).hasFDerivAt.comp u (flux_diff hu).hasFDerivAt
  have he : unitTime a b • (fun x => (flux γ ∘ unitMap a b z) x - triple (-z) 0 0) =
      (unitLinear a b z) ∘ (flux γ) := funext (unit_flux ha hb γ z)
  rw [he] at hl
  exact hl.unique hr

/-- Pull back both components, including the factor from rescaling the time coordinate. -/
theorem unit_entropy_pair (hγ : 1 < γ) (ha : 0 < a) (hb : 0 < b) (z : ℝ)
    {E Q : State → ℝ} (h : EntropyPair γ E Q) :
    EntropyPair γ (E ∘ unitMap a b z) (unitTime a b • (Q ∘ unitMap a b z)) := by
  obtain ⟨hE,hQ,hc,hD⟩ := h
  have hm : MapsTo (unitMap a b z) {u | Physical γ u} {u | Physical γ u} :=
    fun u hu => (unit_physical ha hb γ z u).mpr hu
  have hs := (unit_smooth a b z).contDiffOn (s := {u | Physical γ u})
  refine ⟨hE.comp hs hm, (hQ.comp hs hm).const_smul (unitTime a b), ⟨physical_convex hγ, ?_⟩, ?_⟩
  · intro u hu v hv r s hr hs' hrs
    simp only [Function.comp_apply, unit_combo a b z u v hrs]
    exact hc.2 (hm hu) (hm hv) hr hs' hrs
  · intro u hu
    have hv := hm hu
    have hV := (physical_open hγ).mem_nhds hv
    have he := (hE.contDiffAt hV).differentiableAt (by simp)
    have hq := (hQ.contDiffAt hV).differentiableAt (by simp)
    have hd := unit_deriv a b z u
    rw [((hq.hasFDerivAt.comp u hd).const_smul (unitTime a b)).fderiv,
      (he.hasFDerivAt.comp u hd).fderiv, hD _ hv]
    ext w
    have hfw := DFunLike.congr_fun (unit_flux_deriv ha hb hu z) w
    simp only [smul_apply, comp_apply] at hfw ⊢
    rw [← hfw, map_smul]

end Glass
