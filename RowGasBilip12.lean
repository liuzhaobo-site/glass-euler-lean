import Next.SlabMass
import Paper.Sections.CoordSize
open Real Set Metric
open scoped NNReal
noncomputable section
namespace Glass.Interaction12

/-- Gas logarithmic coordinates and conserved variables induce uniformly
comparable state distances on any fixed compact coordinate set. -/
theorem rowGas_bilip {γ : ℝ} (hg : 1 < γ) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ q ∈ K,
      ‖rowGas γ p-rowGas γ q‖ ≤ C*‖p-q‖ ∧ ‖p-q‖ ≤ C*‖rowGas γ p-rowGas γ q‖ := by
  let H : State → ℝ × ℝ × ℝ := fun u => (log (pressure γ u),u 1,entropy γ u)
  have hG : ContDiff ℝ 1 (rowGas γ) := (rowGas_smooth γ).of_le (by decide)
  obtain ⟨A,hA⟩ := hG.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  let K' := rowGas γ '' K
  have hK' : IsCompact K' := hK.image hG.continuous
  have hP : K' ⊆ {u | Physical γ u} := by
    rintro u ⟨p,hp,rfl⟩
    exact gasState_physical hg _ _ _
  have hlog : ContDiffOn ℝ 1 (fun u => log (pressure γ u)) {u | Physical γ u} :=
    ((pressure_smooth γ).log (fun _ h => h.2.ne')).of_le (by decide)
  have hv : ContDiffOn ℝ 1 (fun u : State => u 1) {u | Physical γ u} :=
    (EuclideanSpace.proj 1 : State →L[ℝ] ℝ).contDiff.contDiffOn
  have hH : ContDiffOn ℝ 1 H {u | Physical γ u} := hlog.prodMk (hv.prodMk ((entropy_smooth hg).of_le (by decide)))
  obtain ⟨B,hB⟩ := ((hH.locallyLipschitzOn (physical_convex hg)).mono hP).exists_lipschitzOnWith_of_compact hK'
  have hInv (p : ℝ × ℝ × ℝ) : H (rowGas γ p) = p := by
    apply Prod.ext
    · simp [H,rowGas,gasState_pressure hg]
    apply Prod.ext
    · rfl
    · simp [H,rowGas,gasState_entropy hg]
  let C := (A:ℝ)+(B:ℝ)+1
  refine ⟨C,by unfold C; positivity,?_⟩
  intro p hp q hq
  refine ⟨(hA.norm_sub_le hp hq).trans (mul_le_mul_of_nonneg_right (by unfold C; linarith [A.coe_nonneg,B.coe_nonneg]) (norm_nonneg _)),?_⟩
  have h := hB.norm_sub_le (show rowGas γ p ∈ K' from ⟨p,hp,rfl⟩) (show rowGas γ q ∈ K' from ⟨q,hq,rfl⟩)
  rw [hInv,hInv] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith [A.coe_nonneg,B.coe_nonneg]) (norm_nonneg _))
end Glass.Interaction12
