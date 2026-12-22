import Paper.Sections.MeanDrift
import Paper.Sections.ConjugateColumn
import Paper.Sections.StationarySlice

/-! §§7.2, 8.4. Read physical mean coordinates from an ambient matrix.
The projection is nonexpansive in the row-sum norm. On a trajectory with
triangular velocity, no correction is needed after the initial time. -/

noncomputable section
open Set Metric Real MeasureTheory Filter
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

def toTri (X : GasMatrix) : GasMatrix := triGroup (X 0 0) (X 0 1) (X 2 2)

@[simp] theorem toTri_triGroup (h v s : ℝ) : toTri (triGroup h v s) = triGroup h v s :=
  rfl

@[simp] theorem toTri_stateMatrix (γ : ℝ) (p : State) :
    toTri (stateMatrix γ p) = stateMatrix γ p := rfl

@[simp] theorem toTri_idem (X : GasMatrix) : toTri (toTri X) = toTri X := rfl

theorem toTri_norm_sub_le (X Y : GasMatrix) :
    ‖toTri X - toTri Y‖ ≤ ‖X - Y‖ := by
  rw [← coe_nnnorm, ← coe_nnnorm (X-Y), NNReal.coe_le_coe,
    Matrix.linfty_opNNNorm_def, Matrix.linfty_opNNNorm_def]
  apply Finset.sup_mono_fun
  intro i _
  apply Finset.sum_le_sum
  intro j _
  fin_cases i <;> fin_cases j <;> simp [toTri, triGroup]

theorem toTri_lipschitz : LipschitzWith 1 toTri := by
  apply LipschitzWith.mk_one
  intro X Y
  rw [dist_eq_norm, dist_eq_norm]
  exact toTri_norm_sub_le X Y

theorem continuous_toTri : Continuous toTri := toTri_lipschitz.continuous

theorem toTri_ball (γ : ℝ) (p : State) :
    ∃ R : ℝ, 0 < R ∧ ∀ X ∈ closedBall (stateMatrix γ p) R,
      (∃ h v s : ℝ, 0 < h ∧ 0 < s ∧ toTri X = triGroup h v s) ∧
      ‖toTri X - stateMatrix γ p‖ ≤ 1 := by
  let P := stateMatrix γ p
  have hh : 0 < P 0 0 := exp_pos _
  have hs : 0 < P 2 2 := exp_pos _
  refine ⟨min 1 (min (P 0 0 / 2) (P 2 2 / 2)), by positivity, ?_⟩
  intro X hx
  rw [mem_closedBall, dist_eq_norm] at hx
  obtain ⟨hone, hsmall⟩ := le_min_iff.mp hx
  obtain ⟨hu, hv⟩ := le_min_iff.mp hsmall
  have h₀ : |X 0 0 - P 0 0| ≤ P 0 0 / 2 := (gasMatrix_entry_le (X-P) 0 0).trans hu
  have h₂ : |X 2 2 - P 2 2| ≤ P 2 2 / 2 := (gasMatrix_entry_le (X-P) 2 2).trans hv
  refine ⟨⟨X 0 0, X 0 1, X 2 2, ?_, ?_, rfl⟩, ?_⟩
  · linarith only [hh, (abs_le.mp h₀).1]
  · linarith only [hs, (abs_le.mp h₂).1]
  · exact (toTri_norm_sub_le X P).trans hone

theorem toTri_ac {A : ℝ → GasMatrix} {H : ℝ}
    (ha : AbsolutelyContinuousOnInterval A 0 H) (h₀ : toTri (A 0) = A 0)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∃ r v s : ℝ, deriv A t = triLie r v s) :
    ∀ t ∈ Icc 0 H, toTri (A t) = A t := by
  intro t ht
  have hH := ht.1.trans ht.2
  have hsub : uIcc 0 t ⊆ uIcc 0 H := by
    rw [uIcc_of_le ht.1, uIcc_of_le hH]
    exact Icc_subset_Icc_right ht.2
  have hfix (i j : Fin 3) (hz : ∀ r v s, triLie r v s i j = 0)
      (hc : toTri (A t) i j = toTri (A 0) i j) : toTri (A t) i j = A t i j := by
    let ev : GasMatrix →L[ℝ] ℝ :=
      { toFun := fun X => X i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := continuous_id.matrix_elem i j }
    have he : ∀ᵐ u ∂volume.restrict (Icc 0 H), ‖deriv (ev ∘ A) u‖ ≤ 0 := by
      filter_upwards [hd, ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae ha.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with u hu hm hdiff
      obtain ⟨r,v,s,heq⟩ := hu
      have hu' : u ∈ uIcc 0 H := by rwa [uIcc_of_le hH]
      rw [(ev.hasFDerivAt.comp_hasDerivAt u (hdiff hu').hasDerivAt).deriv, heq]
      change ‖triLie r v s i j‖ ≤ 0
      rw [hz, norm_zero]
    have hl := ac_drift ht.1 (ev.lipschitzWith.comp_absolutelyContinuousOnInterval (ha.mono hsub))
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) he)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hl
    rw [hc, h₀]
    exact hl.symm
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact hfix _ _ (fun _ _ _ => rfl) rfl

end Glass
