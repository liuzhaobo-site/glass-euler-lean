import Paper.Sections.ColumnEntries
import Paper.Sections.PrincipalColumns

/-! §7. The entire integrated column is determined by the three
Lie-algebra coordinates, including for weighted launch columns. -/
open MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

private theorem tri_of_zeros {M : GasMatrix}
    (hz : ∀ i j : Fin 3, (∀ r t s, triLie r t s i j = 0) → M i j = 0) :
    M = triLie (M 0 0) (M 0 1) (M 2 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triLie]
  all_goals exact hz _ _ (fun _ _ _ => rfl)

theorem tri_conjugate {h t s r u b : ℝ} (hh : h ≠ 0) (hs : s ≠ 0) :
    triGroup h t s * triLie r u b * (triGroup h t s)⁻¹ =
      triLie r (h*u-t*r) b := by
  rw [Matrix.inv_eq_right_inv (triGroup_rightInverse hh hs)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [triGroup,triLie,Matrix.mul_apply,Fin.sum_univ_succ]
  all_goals field_simp
  all_goals ring

theorem tri_column {Z D : ℝ → GasMatrix}
    (hz : ∀ x, ∃ h t s : ℝ, h ≠ 0 ∧ s ≠ 0 ∧ Z x = triGroup h t s)
    (hd : ∀ x, ∃ r u s, D x = triLie r u s) :
    let M := ∫ x, Z x * D x * (Z x)⁻¹
    M = triLie (M 0 0) (M 0 1) (M 2 2) := by
  dsimp only
  apply tri_of_zeros
  intro i j h
  by_cases hi : Integrable (fun x => Z x * D x * (Z x)⁻¹)
  · rw [gasMatrix_integral_entry hi]
    have he (x : ℝ) : (Z x * D x * (Z x)⁻¹) i j = 0 := by
      obtain ⟨a,t,b,ha,hb,he⟩ := hz x
      obtain ⟨r,u,s,hf⟩ := hd x
      rw [he,hf,tri_conjugate ha hb,h]
    simp [he]
  · rw [integral_undef hi]
    rfl

theorem principal_tri {γ : ℝ} (hg : 1 < γ) {Z : ℝ → GasMatrix}
    (hz : ∀ x, ∃ h t s : ℝ, h ≠ 0 ∧ s ≠ 0 ∧ Z x = triGroup h t s)
    (ε : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ι → ℝ)
    (m : ι → ℝ) (φ : ι → ℝ → ℝ) (l : ι) :
    let M := principalColumn γ ε Z p m φ l
    M = triLie (M 0 0) (M 0 1) (M 2 2) :=
  tri_column (D := fun x => deriv (fun t => blendField γ ε p φ (Function.update m l t) x) (m l))
    hz (blend_deriv_triLie hg ε p φ m l)

theorem ordinary_tri {Z : ℝ → GasMatrix}
    (hz : ∀ x, ∃ h t s : ℝ, h ≠ 0 ∧ s ≠ 0 ∧ Z x = triGroup h t s)
    (φ : ℝ → ℝ) (γ r s t : ℝ) :
    let M := ∫ x, Z x * (φ x • gasGenerator γ r s t) * (Z x)⁻¹
    M = triLie (M 0 0) (M 0 1) (M 2 2) := by
  refine tri_column (D := fun x => φ x • gasGenerator γ r s t) hz (fun x => ?_)
  unfold gasGenerator
  exact ⟨_,_,_,tri_scale _ _ _ _⟩

theorem weighted_tri {ι : Type*} [Fintype ι] (w : ι → ℝ) (D : ι → GasMatrix)
    (hd : ∀ i, D i = triLie (D i 0 0) (D i 0 1) (D i 2 2)) :
    let M := ∑ i, w i • D i
    M = triLie (M 0 0) (M 0 1) (M 2 2) := by
  dsimp only
  apply tri_of_zeros
  intro i j h
  have he (l : ι) : D l i j = 0 := by rw [hd l,h]
  simp [Matrix.sum_apply,he]

theorem weighted_ordinary_tri {Z : ℝ → GasMatrix}
    (hz : ∀ x, ∃ h t s : ℝ, h ≠ 0 ∧ s ≠ 0 ∧ Z x = triGroup h t s)
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (φ : ι → ℝ → ℝ) (γ r s t : ℝ) :
    let M := ∑ i, w i • (∫ x, Z x * (φ i x • gasGenerator γ r s t) * (Z x)⁻¹)
    M = triLie (M 0 0) (M 0 1) (M 2 2) :=
  weighted_tri w (fun i => ∫ x, Z x * (φ i x • gasGenerator γ r s t) * (Z x)⁻¹)
    (fun i => ordinary_tri hz (φ i) γ r s t)

end Glass
