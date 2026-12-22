import Paper.Sections.UniformInverse
import Paper.Sections.MatrixDiff
import Paper.Sections.ConjugateColumn

/-! §7. The change of units has put the base velocity at zero.
Use the row-sum operator norm throughout. -/
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem base_column_uniform (γ q S K : ℝ) :
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ ∀ A : GasMatrix, ‖A - gasMatrix γ q 0 S‖ ≤ r →
      ∀ a b t : ℝ, ‖gasGenerator γ a b t‖ ≤ K →
      ‖A * gasGenerator γ a b t * A⁻¹ - gasGenerator γ a b (gasH γ q S*t)‖ ≤
        L * ‖A - gasMatrix γ q 0 S‖ := by
  let P := gasMatrix γ q 0 S
  have hu : IsUnit P := gasMatrix_isUnit _ _ _ _
  obtain ⟨r,B,hr,_,hb,hinv⟩ := uniform_inverse hu
  have hP := hinv P (by simpa using hr.le)
  have hm : 1 ≤ max B K := hb.trans (le_max_left _ _)
  have hpos : 0 < max B K := zero_lt_one.trans_le hm
  refine ⟨r,2*(max B K)^4,hr,by positivity,?_⟩
  intro A ha a b t ht
  obtain ⟨ha',_,hi⟩ := hinv A ha
  have h := conjugate_difference hm hu ha' (hP.2.1.trans (le_max_left _ _))
    (hP.2.2.trans (le_max_left _ _)) (hi.trans (le_max_left _ _))
    (ht.trans (le_max_right _ _)) (le_refl ‖A-P‖)
  simpa only [P, gas_conjugate, mul_zero, zero_mul, sub_zero] using h

theorem base_columns (γ q S : ℝ) :
    ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧ ∀ A M : GasMatrix,
      ‖A - gasMatrix γ q 0 S‖ ≤ r → ∀ a b t : ℝ,
      ((a = 1 ∧ b = 0 ∧ t = -1) ∨ (a = -1 ∧ b = 0 ∧ t = -1) ∨
        (a = 0 ∧ b = -1 ∧ t = 0)) →
      ‖M - A * gasGenerator γ a b t * A⁻¹‖ ≤ η/2 →
      ‖M - gasGenerator γ a b (gasH γ q S*t)‖ ≤ η := by
  let K := max ‖gasGenerator γ 1 0 (-1)‖
    (max ‖gasGenerator γ (-1) 0 (-1)‖ ‖gasGenerator γ 0 (-1) 0‖)
  obtain ⟨d,L,hd,hL,hbound⟩ := base_column_uniform γ q S K
  intro η hη
  refine ⟨min d (η/2/L), by positivity, ?_⟩
  intro A M ha a b t htag hm
  have hk : ‖gasGenerator γ a b t‖ ≤ K := by
    rcases htag with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact le_max_left _ _
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ha
  have hb := hbound A h₁ a b t hk
  have hl := (le_div_iff₀ hL).mp h₂
  rw [mul_comm] at hl
  exact (norm_sub_le_norm_sub_add_norm_sub M (A * gasGenerator γ a b t * A⁻¹) _).trans
    ((add_le_add hm (hb.trans hl)).trans_eq (add_halves η))

end Glass
