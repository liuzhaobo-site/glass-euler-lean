import Paper.Sections.ShockField
import Mathlib.Analysis.Matrix.Normed

/-! §7.1–2. Transfer the coordinate estimates to the actual matrices used
in the spatial ODE, with one constant for both acoustic families and contacts. -/
noncomputable section
open Set
open scoped Matrix.Norms.Operator ContDiff
namespace Glass

set_option backward.isDefEq.respectTransparency false
variable {γ : ℝ}

/-- The Lie algebra chart from the three coordinates of the paper. -/
def generatorMap (γ : ℝ) : State →L[ℝ] GasMatrix :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => gasGenerator γ (p 0) (p 1) (p 2)
      map_add' := by
        intro p q
        ext i j
        fin_cases i <;> fin_cases j <;> simp [gasGenerator,triLie]
        ring
      map_smul' := by
        intro a p
        ext i j
        fin_cases i <;> fin_cases j <;> simp [gasGenerator,triLie]
        ring }

theorem generatorMap_field (γ ε : ℝ) :
    generatorMap γ ∘ fieldCoords γ ε = shockField γ ε := rfl

theorem shockField_zero (hg : 1 < γ) (ε : ℝ) :
    shockField γ ε 0 = gasGenerator γ (-ε) 0 (-1) := by
  rw [shockField,(field_base hg ε).1,(field_base hg ε).2]

theorem generator_zero (hg : 1 < γ) :
    shockField γ (-1) 0 = gasGenerator γ 1 0 (-1) ∧
    shockField γ 1 0 = gasGenerator γ (-1) 0 (-1) := by
  rw [shockField_zero hg,neg_neg,shockField_zero hg]
  exact ⟨rfl,rfl⟩

theorem shockField_smooth (hg : 1 < γ) (ε : ℝ) :
    ContDiff ℝ ∞ (shockField γ ε) :=
  (generatorMap γ).contDiff.comp (field_smooth hg ε)

theorem shockField_deriv (hg : 1 < γ) (ε m : ℝ) :
    HasDerivAt (shockField γ ε) (generatorMap γ (deriv (fieldCoords γ ε) m)) m :=
  (generatorMap γ).hasFDerivAt.comp_hasDerivAt m
    (((field_smooth hg ε).differentiable (by simp)) m).hasDerivAt

theorem shockField_bound (hg : 1 < γ) (ε : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ m ∈ Icc (0:ℝ) 1,
      ‖shockField γ ε m‖ ≤ K ∧ ‖deriv (shockField γ ε) m‖ ≤ K*m := by
  obtain ⟨C,hC,hb⟩ := field_rate hg ε
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (shockField_smooth hg ε).continuous.continuousOn
  refine ⟨max B (‖generatorMap γ‖*C+1), lt_max_of_lt_right (by positivity),
    fun m hm => ⟨(hB m hm).trans (le_max_left _ _),?_⟩⟩
  rw [(shockField_deriv hg ε m).deriv]
  calc
    _ ≤ ‖generatorMap γ‖ * ‖deriv (fieldCoords γ ε) m‖ := (generatorMap γ).le_opNorm _
    _ ≤ ‖generatorMap γ‖ * (C*m) :=
      mul_le_mul_of_nonneg_left (hb m hm) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) hm.1

theorem generator_bound (hg : 1 < γ) :
    ∃ K : ℝ, 0 < K ∧ (∀ ε : ℝ, ε = -1 ∨ ε = 1 → ∀ m ∈ Icc (0:ℝ) 1,
      ‖shockField γ ε m‖ ≤ K ∧ ‖deriv (shockField γ ε) m‖ ≤ K*m) ∧
      ‖gasGenerator γ 0 (-1) 0‖ ≤ K := by
  obtain ⟨A,hA,ha⟩ := shockField_bound hg (-1)
  obtain ⟨D,_,hd⟩ := shockField_bound hg 1
  let K := max (max A D) ‖gasGenerator γ 0 (-1) 0‖
  have h₁ : A ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : D ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨K,hA.trans_le h₁,?_,le_max_right _ _⟩
  rintro ε (rfl | rfl) m hm
  · exact ⟨(ha m hm).1.trans h₁,
      (ha m hm).2.trans (mul_le_mul_of_nonneg_right h₁ hm.1)⟩
  · exact ⟨(hd m hm).1.trans h₂,
      (hd m hm).2.trans (mul_le_mul_of_nonneg_right h₂ hm.1)⟩

/-- Changing the argument of the generator within a group of mass M.
Taking the second argument zero gives the quadratic error at the origin. -/
theorem shockField_gap (hg : 1 < γ) {ε K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ m ∈ Icc (0:ℝ) 1, ‖deriv (shockField γ ε) m‖ ≤ K*m)
    {M x y : ℝ} (hM : M ≤ 1) (hx : x ∈ Icc 0 M) (hy : y ∈ Icc 0 M) :
    ‖shockField γ ε x - shockField γ ε y‖ ≤ K*M*|x-y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0:ℝ) M).norm_image_sub_le_of_norm_deriv_le
      (fun m _ => ((shockField_smooth hg ε).differentiable (by simp)) m)
      (fun m hm => (hd m ⟨hm.1,hm.2.trans hM⟩).trans
        (mul_le_mul_of_nonneg_left hm.2 hK)) hy hx

end Glass
