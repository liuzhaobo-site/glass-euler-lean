import Next.PrincipalLocal

/-! §§7.2, 8.4. One Lipschitz constant for all mass columns, uniform
in the initial centres, time, stationary centres and principal set. -/
open Set
open scoped Classical Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ r δ C w : ℝ} {φ H₀ : ℝ → ℝ}

theorem SliceRange.columns_lip (h : SliceRange γ (reference γ) r δ C)
    (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ),
      ∀ v ∈ localDomain γ r δ L κ ν, ∀ u ∈ localDomain γ r δ L κ ν, ∀ i,
      ‖snapshotColumns γ H₀ φ w Z Y S t v i -
        snapshotColumns γ H₀ φ w Z Y S t u i‖ ≤ K * dist v u := by
  let B := max ‖gasGenerator γ (-1) 0 (-1)‖ ‖gasGenerator γ 0 (-1) 0‖
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨A,hA,ha⟩ := h.principal_lip L κ ν (Fin L) hg hc hφ hw
  obtain ⟨D,_,hd⟩ := h.principal_lip L κ ν κ hg hc hφ hw
  obtain ⟨O,_,ho⟩ := h.ordinary_lip L κ ν hg hc hφ hw hB
  let K := max A (max D O)
  have hAK : A ≤ K := le_max_left _ _
  have hDK : D ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hOK : O ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hA.trans hAK,?_⟩
  intro Z Y S t v hv u hu i
  have hb (j : Labels (Fin L) κ ν) (R : GasMatrix) (hR : ‖R‖ ≤ B) :=
    (ho Z Y S t v hv u hu j R R hR hR (by rw [sub_self,norm_zero]; exact mul_nonneg hB dist_nonneg)).trans
      (mul_le_mul_of_nonneg_right hOK dist_nonneg)
  rcases i with (l|d)|k
  · have hp (i j : Fin L) : groupWeight H₀ w Z t i j ∈ Icc (0:ℝ) 1 := by
      unfold groupWeight cutArray
      split
      · exact right_mem_Icc.mpr zero_le_one
      exact cutWeight_range hc _ _ _
    exact (ha Z Y S t v hv u hu (-1) (Or.inl rfl) _ hp la
      (fun _ _ he => Sum.inl.inj (Sum.inl.inj he)) l).trans
      (mul_le_mul_of_nonneg_right hAK dist_nonneg)
  · simp only [snapshotColumns,sliceColumns,Sum.elim_inl,Sum.elim_inr]
    by_cases he : d ∈ S
    · simp only [ite_eq_left he]
      let p := fun i j : κ => if i = j then (1:ℝ) else 0
      have hp (i j : κ) : p i j ∈ Icc (0:ℝ) 1 := by
        unfold p
        split <;> simp
      exact (hd Z Y S t v hv u hu 1 (Or.inr rfl) p hp ld
        (fun _ _ he => Sum.inr.inj (Sum.inl.inj he)) d).trans
        (mul_le_mul_of_nonneg_right hDK dist_nonneg)
    · simp only [ite_eq_right he]
      exact hb (ld d) (gasGenerator γ (-1) 0 (-1)) (le_max_left _ _)
  · exact hb (lk k) (gasGenerator γ 0 (-1) 0) (le_max_right _ _)

end Glass.LeafTable
