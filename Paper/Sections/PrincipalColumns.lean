import Paper.Sections.ColumnEntries
import Paper.Sections.AcousticDiagonal
import Paper.Sections.RowMatrix
import Paper.Sections.AcousticColumns

/-! Coordinate identities and perturbation estimates for principal columns. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

def principalColumn {ι : Type} [Fintype ι] [DecidableEq ι]
    (γ ε : ℝ) (Z : ℝ → GasMatrix) (p : ι → ι → ℝ) (m : ι → ℝ) (φ : ι → ℝ → ℝ) (l : ι) :=
  ∫ x, Z x * deriv (fun t => blendField γ ε p φ (Function.update m l t) x) (m l) * (Z x)⁻¹

theorem principal_columns {γ : ℝ} (hg : 1 < γ) {P : GasMatrix} (hP : IsUnit P)
    {C : ℝ} (hC : 0 < C) :
    ∃ r c L : ℝ, 0 < r ∧ 0 < c ∧ 0 < L ∧
    ∀ A : GasMatrix, ‖A-P‖ ≤ r → ∀ V : ℝ, 0 ≤ V → V ≤ c →
    ∀ Z : ℝ → GasMatrix, Continuous Z → (∀ x, ‖Z x-A‖ ≤ C*V) →
    (∀ x, ∃ h t s : ℝ, h ≠ 0 ∧ s ≠ 0 ∧ Z x = triGroup h t s) →
    ∀ ε : ℝ, ε = -1 ∨ ε = 1 →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ι → ℝ) (m : ι → ℝ),
      (∀ i j, p i j ∈ Icc (0:ℝ) 1) → (∀ i, 0 ≤ m i) → (∑ i, m i) ≤ 2*V →
    ∀ φ : ι → ℝ → ℝ, (∀ i, Integrable (φ i)) → (∀ i x, 0 ≤ φ i x) →
      (∀ i, (∫ x, φ i x) = 1) → ∀ l : ι,
    let M := principalColumn γ ε Z p m φ l
    ‖M - A * gasGenerator γ (-ε) 0 (-1) * A⁻¹‖ ≤ L*V ∧ columnQ γ M = -ε ∧
    (ε = -1 → M 2 2 ∈ Icc 0 (4*shockCoeff γ*(∑ i, m i)^2)) ∧
    (ε = 1 → (∀ i j, p i j = if i = j then 1 else 0) → M 2 2 = -deriv (jump γ) (m l)) := by
  obtain ⟨r,c,L,hr,hc,hL,h⟩ := acoustic_columns hg hP hC
  refine ⟨r,min c (1/4),L,hr,by positivity,hL,?_⟩
  intro A ha V hv hs Z hZ hz htri ε he ι inst dec p m hp hm ht φ hi hn hu l M
  obtain ⟨hint,hl⟩ := h A ha V hv (le_min_iff.mp hs).1 Z hZ hz ε he p m hp hm ht φ hi hn hu l
  have hd := blend_column_entries hg ε p φ m l htri hint
  refine ⟨hl,columnQ_eq hg ?_,?_,?_⟩
  · unfold M principalColumn
    rw [hd.1,hd.2]
    exact (acoustic_diagonal hg ε p φ m l hi hu).2.2.1
  · rintro rfl
    unfold M principalColumn
    rw [hd.2]
    exact acoustic_diagonal_a hg p φ m l hi hu hp hm (by linarith [(le_min_iff.mp hs).2])
  · rintro rfl hdiag
    unfold M principalColumn
    rw [hd.2]
    exact acoustic_diagonal_d hg p φ m l hi hu hdiag

end Glass

