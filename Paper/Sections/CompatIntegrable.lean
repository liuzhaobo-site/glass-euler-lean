import Paper.Sections.RunIntegrable

/-! §9.3. Integrability of the logarithmic compatibility error at a
fixed precision. No smallness bound on its integral is required. -/
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator NNReal
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H γ : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {p : State} {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
    {R : ℝ → Labels ι κ ν → GasMatrix}

theorem BookMotion.compat_integrable (hm : BookMotion a d k γ p U A v m R)
    (hg : 1 < γ) (hH : 0 ≤ H)
    (hv : ∀ l, AEStronglyMeasurable (fun t => v t l) (dx H))
    (hR : ∀ l, AEStronglyMeasurable (fun t => R t l) (dx H))
    (hu : ContinuousOn (Function.uncurry U) (Icc 0 H ×ˢ Icc (0:ℝ) 1))
    {J : ℝ≥0} (hl : ∀ x, LipschitzOnWith J (fun t => trialZ γ U t x) (Icc 0 H)) :
    IntegrableOn (fun z => ‖compatError (trialZ γ U)
      (trialPhi (bandsQ a d k) v R) z.1 z.2‖) (strip 1 H) := by
  let Z := Function.uncurry (trialZ γ U)
  let K := Icc 0 H ×ˢ Icc (0:ℝ) 1
  have hs : MeasurableSet (strip 1 H) := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : strip 1 H ⊆ K := fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hz : ContinuousOn Z K := hm.matrix_continuousOn hg hu
  have hi : ContinuousOn (fun z => (Z z)⁻¹) K := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    intro z h
    have he : IsUnit (Z z) := gasMatrix_isUnit _ _ _ _
    exact (differentiableAt_inverse (𝕜 := ℝ) he).continuousAt.comp_continuousWithinAt (hz z h)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hz
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hi
  have ht : IntegrableOn (Function.uncurry (matrixTime (trialZ γ U))) (strip 1 H) := by
    have : IsFiniteMeasure (volume.restrict (strip 1 H)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_mono hsub |>.trans_lt hK.measure_lt_top⟩
    apply Integrable.of_bound (time_measurable_on_strip hH hz) (J : ℝ)
    exact ae_restrict_of_forall_mem hs fun z h =>
      norm_deriv_le_of_lipschitzOn (Icc_mem_nhds h.1.1 h.1.2) (hl z.2)
  have hΦ := (hm.mix_integrable hg hv hR).2.integrable.bdd_mul
    ((hz.mono hsub).aestronglyMeasurable hs)
    (c := C) (ae_restrict_of_forall_mem hs fun z h => hC z (hsub h))
  exact ((ht.integrable.add hΦ).mul_bdd ((hi.mono hsub).aestronglyMeasurable hs)
    (c := D) (ae_restrict_of_forall_mem hs fun z h => hD z (hsub h))).norm

end Glass
