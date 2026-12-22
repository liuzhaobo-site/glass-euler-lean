import Next.PaymentContinuous
import Next.PaymentLocal
import Next.ColumnsLocal
import Next.RegularArrays

/-! Unconditional regularity of the actual rows on the mass neighbourhood. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ r δ C w : ℝ} {φ H₀ : ℝ → ℝ} {L N : ℕ}
    {κ ν : Type} [Fintype κ] [Fintype ν]

theorem SliceRange.matrix_bounds (h : SliceRange γ (reference γ) r δ C)
    (L : ℕ) (S : Finset κ) (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) (hw : 0 < meshWidth 0 N) :
    ∃ J, MatrixBounds γ H₀ φ r δ N L S J := by
  obtain ⟨A,hA,ha⟩ := h.columns_lip L κ (Fin (10*N)) hg hc hφ hw
  obtain ⟨B,_,hb⟩ := h.payment_lip L κ hg hc hφ hw
  refine ⟨max A B,hA.trans (le_max_left _ _),?_,?_,?_,?_⟩
  · intro Z t v hv u hu i
    exact (ha Z (meshCenter N) S t v hv u hu i).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · intro Z t P hp v hv u hu x l d
    exact (hb Z t S P v hv u hu x l d (hp.refl l)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · intro v hv i
    exact h.columns_continuous hg hc hφ hw (meshCenter N) S v hv i
  · intro v hv P _ x l d
    exact h.payment_continuous hg hc hφ hw S v hv P x l d

variable {H c b K D M B : ℝ} {n : ℕ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {hN : 0 < N}

theorem RowRange.actual_arrays (hr : RowRange γ r δ C K D) (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (hB : B ≤ δ) (σ : Order H N n) :
    ∃ L, ArrayBounds γ H₀ hw (actualPairs γ H₀ φ c b σ) M B r L := by
  obtain ⟨J,hJ⟩ := hr.matrix_bounds (count H N n) (principalSet H N n) hg hc hφ hw.1
  exact hJ.arrays hr hg hc hφ hf hB σ

theorem RowRange.actual_cells (hr : RowRange γ r δ C K D) (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (hB : B ≤ δ)
    (hin : InwardRegion (sampled H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ
      (actualBook γ H₀ φ c b σ hN)))) (initialState γ σ) (massRegion γ M B r H N n)) :
    ∃ k, CellBounds γ H₀ φ hw (actualBook γ H₀ φ c b σ hN) k M B r := by
  obtain ⟨L,hL⟩ := hr.actual_arrays (hw := hw) (c := c) (b := b) (M := M) hg hc hφ hf hB σ
  exact hL.cells hr.toSliceRange hc hφ hf hB hin

end Glass.LeafTable
