import Next.SliceBound
import Paper.Sections.TransverseRate

/-! §8.1. The transverse correction on an arbitrary region of the line
at a single state. No time evolution or smallness of masses is needed. -/
open MeasureTheory Set Filter
open scoped Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {γ γ' w : ℝ} {H₀ φ : ℝ → ℝ}

theorem slice_transverse_iff (hg : 1 < γ) (H₀ : ℝ → ℝ) (w : ℝ)
    (Z : Fin L → ℝ) (S : Finset κ) (t : ℝ) (v : SliceState L κ ν)
    (i : Labels (Fin L) κ ν) :
    i ∈ transverseLabels γ (sliceField γ H₀ w Z S t v) ↔
      (∃ j : κ, i = ld j) ∨ ∃ r : ν, i = lk r := by
  have ha (ε m : ℝ) : columnQ γ (shockField γ ε m) = -ε := columnQ_eq hg rfl
  have hk : columnQ γ (gasGenerator γ 0 (-1) 0) = 0 := columnQ_eq hg rfl
  rcases i with (l|j)|r <;>
    simp [transverseLabels,sliceField,ha,hk,ld,lk]

theorem slice_transverse_eq (hg : 1 < γ) (hg' : 1 < γ')
    (H₀ H₀' : ℝ → ℝ) (w w' : ℝ) (Z Z' : Fin L → ℝ) (S S' : Finset κ)
    (t t' : ℝ) (v v' : SliceState L κ ν) :
    transverseLabels γ (sliceField γ H₀ w Z S t v) =
      transverseLabels γ' (sliceField γ' H₀' w' Z' S' t' v') := by
  ext i
  exact (slice_transverse_iff hg H₀ w Z S t v i).trans
    (slice_transverse_iff hg' H₀' w' Z' S' t' v' i).symm

theorem slice_sound_bound (hg : 1 < γ) (hc : IsCutProfile H₀)
    (w : ℝ) (Z : Fin L → ℝ) (S : Finset κ) (t : ℝ)
    (v : SliceState L κ ν) (i : Labels (Fin L) κ ν) :
    |soundRate γ (sliceField γ H₀ w Z S t v i)| ≤ 1 := by
  have hn := (sliceMass_bounds (w := w) hc Z S t v i).1
  let m := sliceMass H₀ w Z S t v i
  obtain ⟨hl,hu⟩ := acoustic_weight_nonneg_mass hg hn
  have hb (σ : ℝ) (hs : σ = 1 ∨ σ = -1) : |soundRate γ (shockField γ (-σ) m)| ≤ 1 := by
    rw [sound_acoustic hg,abs_mul,abs_of_nonneg (show 0 ≤ acousticWeight γ m from
      le_trans (by norm_num) hl)]
    rcases hs with rfl|rfl <;> simpa only [abs_neg,abs_one,one_mul] using hu
  dsimp only [m] at hb
  rcases i with (l|j)|r
  · exact hb 1 (Or.inl rfl)
  · have hh := hb (-1) (Or.inr rfl)
    rw [neg_neg] at hh
    exact hh
  · exact sound_bound hg (V := 0) (by norm_num) (Or.inl rfl)

theorem slice_correction_bound (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) (hw : 0 < w) (Z : Fin L → ℝ)
    (Y : ν → ℝ) (S : Finset κ) (t : ℝ) (v : SliceState L κ ν) (E : Set ℝ) :
    |speedCorrection γ (sliceQ φ w Y v) (sliceField γ H₀ w Z S t v) E| ≤
      positiveTotal v.2.1 := by
  let I := transverseLabels γ (sliceField γ H₀ w Z S t v)
  have hq := sliceQ_spec hφ hw Y v
  have hsub : (∑ i ∈ I, ∫ x, sliceQ φ w Y v i x) ≤ positiveTotal v.2.1 := by
    rw [← sliceQ_total hφ hw Y v]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      (fun i _ _ => integral_nonneg (hq i).2.1)
  unfold speedCorrection
  rw [integral_finsetSum _ (fun i _ => ((hq i).2.2.1.mul_const _).integrableOn)]
  simp_rw [integral_mul_const]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hsub)
  refine Finset.sum_le_sum fun i _ => ?_
  have hn : 0 ≤ ∫ x in E, sliceQ φ w Y v i x := integral_nonneg (hq i).2.1
  rw [abs_mul,abs_of_nonneg hn]
  exact (mul_le_of_le_one_right hn (slice_sound_bound hg hc w Z S t v i)).trans
    (setIntegral_le_integral (hq i).2.2.1 (Eventually.of_forall (hq i).2.1))

end Glass.LeafTable
