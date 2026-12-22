import Next.Snapshot

/-! §§7.2–7.3. Bounds on the entire instantaneous mass region. -/
noncomputable section
open Set Metric Real MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {L : ℕ} {κ ν : Type}

variable [Fintype κ] [Fintype ν] {H₀ φ : ℝ → ℝ} {γ w : ℝ}

theorem sliceQ_total (hφ : IsLeafKernel φ) (hw : 0 < w) (Y : ν → ℝ)
    (v : SliceState L κ ν) : (∑ i, ∫ x, sliceQ φ w Y v i x) = positiveTotal v.2.1 :=
  Finset.sum_congr rfl (fun i _ => (sliceQ_spec hφ hw Y v i).2.2.2)

theorem sliceMass_bounds (hc : IsCutProfile H₀) (Z : Fin L → ℝ) (S : Finset κ)
    (t : ℝ) (v : SliceState L κ ν) (i : Labels (Fin L) κ ν) :
    sliceMass H₀ w Z S t v i ∈ Icc 0 (positiveTotal v.2.1) := by
  have hn : 0 ≤ positiveTotal v.2.1 := Finset.sum_nonneg fun _ _ => le_max_right _ _
  rcases i with (l|j)|r
  · have hl : (∑ i : Fin L, max (v.2.1 (la i)) 0) ≤ positiveTotal v.2.1 := by
      simp only [positiveTotal,Fintype.sum_sum_type]
      apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun _ _ => le_max_right _ _)
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_right _ _)
    refine Icc_subset_Icc_right hl (blendMass_bounds
      (p := groupWeight H₀ w Z t) ?_ (fun i => le_max_right _ _) l)
    intro i j
    unfold groupWeight cutArray
    split
    · exact right_mem_Icc.mpr zero_le_one
    exact cutWeight_range hc _ _ _
  · change (if j ∈ S then max (v.2.1 (ld j)) 0 else 0) ∈ _
    split
    · exact ⟨le_max_right _ _, Finset.single_le_sum (f := fun i => max (v.2.1 i) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ _)⟩
    · exact left_mem_Icc.mpr hn
  · exact left_mem_Icc.mpr hn

theorem sliceField_label (hc : IsCutProfile H₀) (Z : Fin L → ℝ) (S : Finset κ)
    (t : ℝ) {v : SliceState L κ ν} (hm : positiveTotal v.2.1 ≤ 1) (i : Labels (Fin L) κ ν) :
    LabelField γ (sliceField γ H₀ w Z S t v i) := by
  have h := Icc_subset_Icc_right hm (sliceMass_bounds (w := w) hc Z S t v i)
  rcases i with (l|j)|r
  · exact Or.inr ⟨-1,Or.inl rfl,_,h,rfl⟩
  · exact Or.inr ⟨1,Or.inr rfl,_,h,rfl⟩
  · exact Or.inl rfl

end Glass.LeafTable

