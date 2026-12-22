import Paper.Sections.ColumnIntegral
import Paper.Sections.Relative

/-! §7.2. The pressure and entropy coordinates use the diagonal entries
of the integrated, conjugated mass derivative. -/
open MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass

attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem gasMatrix_integral_entry {F : ℝ → GasMatrix} (hi : Integrable F) (i j : Fin 3) :
    (∫ x, F x) i j = ∫ x, F x i j := by
  let ev : GasMatrix →L[ℝ] ℝ :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_id.matrix_elem i j }
  exact (ev.integral_comp_comm hi).symm

theorem conjugate_entries {A D : GasMatrix} {h t s : ℝ}
    (hh : h ≠ 0) (hs : s ≠ 0) (ha : A = triGroup h t s) (hd : D 1 0 = 0) :
    (A * D * A⁻¹) 0 0 = D 0 0 ∧ (A * D * A⁻¹) 2 2 = D 2 2 := by
  rw [ha, Matrix.inv_eq_right_inv (triGroup_rightInverse hh hs)]
  simp [triGroup, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, hd]
  constructor <;> field_simp

theorem column_entries {Z D : ℝ → GasMatrix}
    (hz : ∀ x, ∃ h t s : ℝ, h ≠ 0 ∧ s ≠ 0 ∧ Z x = triGroup h t s)
    (hd : ∀ x, D x 1 0 = 0) (hi : Integrable (fun x => Z x * D x * (Z x)⁻¹)) :
    (∫ x, Z x * D x * (Z x)⁻¹) 0 0 = (∫ x, D x 0 0) ∧
    (∫ x, Z x * D x * (Z x)⁻¹) 2 2 = (∫ x, D x 2 2) := by
  have he (x : ℝ) : (Z x * D x * (Z x)⁻¹) 0 0 = D x 0 0 ∧
      (Z x * D x * (Z x)⁻¹) 2 2 = D x 2 2 := by
    obtain ⟨h,t,s,hh,hs,hZ⟩ := hz x
    exact conjugate_entries hh hs hZ (hd x)
  rw [gasMatrix_integral_entry hi, gasMatrix_integral_entry hi]
  simp [fun x => (he x).1, fun x => (he x).2]

variable {γ : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem blend_deriv_triLie (hg : 1 < γ) (ε : ℝ) (p : ι → ι → ℝ)
    (φ : ι → ℝ → ℝ) (m : ι → ℝ) (l : ι) (x : ℝ) :
    ∃ r u s : ℝ, deriv (fun t => blendField γ ε p φ (Function.update m l t) x) (m l)
      = triLie r u s := by
  have hd := blendField_partial hg ε p φ m l x
  rw [hd.deriv]
  let D := blendColumn γ ε p φ m l x
  have he (i j : Fin 3) (h : ∀ a b c, triLie a b c i j = 0) : D i j = 0 := by
    have ht : HasDerivAt (fun t => blendField γ ε p φ (Function.update m l t) x i j)
        (D i j) (m l) := hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j
    have hzero : (fun t => blendField γ ε p φ (Function.update m l t) x i j)
        = (fun _ => (0:ℝ)) := by
      funext t
      simp [blendField,Matrix.sum_apply,shockField,gasGenerator,h]
    rw [hzero] at ht
    exact ht.unique (hasDerivAt_const _ _)
  refine ⟨D 0 0, D 0 1, D 2 2, ?_⟩
  change D = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triLie]
  all_goals exact he _ _ (fun _ _ _ => rfl)

theorem blend_column_entries (hg : 1 < γ) (ε : ℝ) (p : ι → ι → ℝ)
    (φ : ι → ℝ → ℝ) (m : ι → ℝ) (l : ι) {Z : ℝ → GasMatrix}
    (hz : ∀ x, ∃ h t s : ℝ, h ≠ 0 ∧ s ≠ 0 ∧ Z x = triGroup h t s)
    (hi : Integrable (fun x => Z x *
      deriv (fun t => blendField γ ε p φ (Function.update m l t) x) (m l) * (Z x)⁻¹)) :
    let D := fun x => deriv (fun t => blendField γ ε p φ (Function.update m l t) x) (m l)
    (∫ x, Z x * D x * (Z x)⁻¹) 0 0 = (∫ x, D x 0 0) ∧
    (∫ x, Z x * D x * (Z x)⁻¹) 2 2 = (∫ x, D x 2 2) := by
  refine column_entries hz ?_ hi
  intro x
  obtain ⟨r,u,s,he⟩ := blend_deriv_triLie hg ε p φ m l x
  rw [he]
  rfl

end Glass
