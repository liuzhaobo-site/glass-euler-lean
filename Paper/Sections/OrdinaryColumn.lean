import Paper.Sections.AcousticColumns
import Paper.Sections.ColumnEntries

/-! §7.2. Ordinary d and stationary k columns. The d launch weights
are arbitrary nonnegative normalized weights, held fixed at a launch. -/
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
set_option backward.isDefEq.respectTransparency false
attribute [local instance] gasMatrixOpTopology

variable {γ C : ℝ} {P : GasMatrix}

theorem ordinary_columns (hg : 1 < γ) (hP : IsUnit P) (hC : 0 < C) :
    ∃ r c L : ℝ, 0 < r ∧ 0 < c ∧ 0 < L ∧
    ∀ A : GasMatrix, ‖A-P‖ ≤ r → ∀ V : ℝ, 0 ≤ V → V ≤ c →
    ∀ Z : ℝ → GasMatrix, Continuous Z → (∀ x, ‖Z x-A‖ ≤ C*V) →
    ∀ R : GasMatrix, R = gasGenerator γ (-1) 0 (-1) ∨ R = gasGenerator γ 0 (-1) 0 →
    ∀ φ : ℝ → ℝ, Integrable φ → (∀ x, 0 ≤ φ x) → (∫ x, φ x) = 1 →
    let D := fun x => φ x • R
    Integrable (fun x => Z x * D x * (Z x)⁻¹) ∧
    ‖(∫ x, Z x * D x * (Z x)⁻¹) - A * R * A⁻¹‖ ≤ L*V := by
  obtain ⟨d,B,hd,_,hB,hu⟩ := uniform_inverse hP
  obtain ⟨K,_,hG,hk⟩ := generator_bound hg
  let W := max B K
  have hw : 1 ≤ W := hB.trans (le_max_left ..)
  have hw' : 0 < W := zero_lt_one.trans_le hw
  refine ⟨d/2,d/2/C,2*W^4*C,by positivity,by positivity,by positivity,?_⟩
  intro A hA V _ hs Z hc hz R hR φ hi hn hφ
  have hs' := (le_div_iff₀ hC).mp hs
  have hz' (x) := hu (Z x) (by
    have h := norm_sub_le_norm_sub_add_norm_sub (Z x) A P
    linarith [hz x])
  obtain ⟨ha,ha₁,ha₂⟩ := hu A (by linarith)
  have hr : ‖R‖ ≤ K := by
    rcases hR with rfl|rfl
    · rw [← (generator_zero hg).2]
      exact (hG 1 (Or.inr rfl) 0 ⟨le_rfl,zero_le_one⟩).1
    · exact hk
  obtain ⟨hint,he⟩ := conjugate_column hw ha (fun x => (hz' x).1) hc
    (ha₁.trans (le_max_left ..)) (ha₂.trans (le_max_left ..)) (hr.trans (le_max_right ..))
    (fun x => (hz' x).2.1.trans (le_max_left ..))
    (fun x => (hz' x).2.2.trans (le_max_left ..)) hz (hi.smul_const R) hi hn hφ
    (η := 0) (by simp)
  exact ⟨hint,he.trans_eq (by ring)⟩

variable {ι : Type*} [Fintype ι]

/-- Averaging over an arbitrary number of ordinary d labels preserves
the common error bound and both diagonal entries exactly. -/
theorem weighted_d_column {L V : ℝ} {A : GasMatrix} {D : ι → GasMatrix}
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (he : ∀ i, ‖D i - A * gasGenerator γ (-1) 0 (-1) * A⁻¹‖ ≤ L*V)
    (hd : ∀ i, D i 0 0 = -alpha γ ∧ D i 2 2 = 0) :
    let M := ∑ i, w i • D i
    ‖M - A * gasGenerator γ (-1) 0 (-1) * A⁻¹‖ ≤ L*V ∧
    M 0 0 = -alpha γ ∧ M 2 2 = 0 := by
  intro M
  let T := A * gasGenerator γ (-1) 0 (-1) * A⁻¹
  have hsub : M - T = ∑ i, w i • (D i - T) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hn,one_smul,M]
  refine ⟨?_,?_,?_⟩
  · change ‖M-T‖ ≤ _
    rw [hsub]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, w i * (L*V) := Finset.sum_le_sum fun i _ => by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (he i) (hw i)
      _ = _ := by rw [← Finset.sum_mul,hn,one_mul]
  · simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, fun i => (hd i).1,
      ← Finset.sum_mul,hn,one_mul]
  · simp [M, Matrix.sum_apply, fun i => (hd i).2]

theorem ordinary_column_entries {Z : ℝ → GasMatrix} {φ : ℝ → ℝ}
    (hz : ∀ x, ∃ h t s : ℝ, h ≠ 0 ∧ s ≠ 0 ∧ Z x = triGroup h t s)
    (hφ : (∫ x, φ x) = 1) (γ r s t : ℝ)
    (hi : Integrable (fun x => Z x * (φ x • gasGenerator γ r s t) * (Z x)⁻¹)) :
    let M := ∫ x, Z x * (φ x • gasGenerator γ r s t) * (Z x)⁻¹
    M 0 0 = alpha γ*r + beta γ*s ∧ M 2 2 = s := by
  obtain ⟨h₁,h₂⟩ := column_entries (D := fun x => φ x • gasGenerator γ r s t)
    hz (by intro x; simp [gasGenerator,triLie]) hi
  dsimp only
  rw [h₁,h₂]
  simp [gasGenerator,triLie,integral_mul_const,hφ]

/-- A single choice of constants for ordinary k and the weighted d column.
The average uses the actual conjugated integral of each shape. -/
theorem ordinary_pair (hg : 1 < γ) (hP : IsUnit P) (hC : 0 < C) :
    ∃ r c L : ℝ, 0 < r ∧ 0 < c ∧ 0 < L ∧
    ∀ A : GasMatrix, ‖A-P‖ ≤ r → ∀ V : ℝ, 0 ≤ V → V ≤ c →
    ∀ Z : ℝ → GasMatrix, Continuous Z → (∀ x, ‖Z x-A‖ ≤ C*V) →
      (∀ x, ∃ h t s : ℝ, h ≠ 0 ∧ s ≠ 0 ∧ Z x = triGroup h t s) →
    ∀ {κ : Type} [Fintype κ] (w : κ → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    ∀ φ : κ → ℝ → ℝ, (∀ i, Integrable (φ i)) → (∀ i x, 0 ≤ φ i x) →
      (∀ i, (∫ x, φ i x) = 1) →
    ∀ ψ : ℝ → ℝ, Integrable ψ → (∀ x, 0 ≤ ψ x) → (∫ x, ψ x) = 1 →
    let d := gasGenerator γ (-1) 0 (-1)
    let k := gasGenerator γ 0 (-1) 0
    let D := ∑ i, w i • (∫ x, Z x * (φ i x • d) * (Z x)⁻¹)
    let B := ∫ x, Z x * (ψ x • k) * (Z x)⁻¹
    (‖D - A*d*A⁻¹‖ ≤ L*V ∧ D 0 0 = -alpha γ ∧ D 2 2 = 0) ∧
    (‖B - A*k*A⁻¹‖ ≤ L*V ∧ B 0 0 = -beta γ ∧ B 2 2 = -1) := by
  obtain ⟨r,c,L,hr,hc,hL,h⟩ := ordinary_columns hg hP hC
  refine ⟨r,c,L,hr,hc,hL,?_⟩
  intro A hA V hv hs Z hZ he hz κ inst w hw hn φ hi hp hφ ψ hi' hp' hψ d k D B
  have hd (i : κ) := h A hA V hv hs Z hZ he d (Or.inl rfl) (φ i) (hi i) (hp i) (hφ i)
  have hk := h A hA V hv hs Z hZ he k (Or.inr rfl) ψ hi' hp' hψ
  refine ⟨weighted_d_column (A := A) (γ := γ) (L := L) (V := V)
    (D := fun i => ∫ x, Z x * (φ i x • d) * (Z x)⁻¹) hw hn
    (fun i => (hd i).2) ?_,hk.2,?_⟩
  · intro i
    simpa only [mul_neg_one,mul_zero,add_zero] using
      ordinary_column_entries hz (hφ i) γ (-1) 0 (-1) (hd i).1
  · simpa only [mul_neg_one,mul_zero,zero_add] using
      ordinary_column_entries hz hψ γ 0 (-1) 0 hk.1

end Glass
