import Paper.Sections.ProjectionCost
import Mathlib.Algebra.Order.Group.MinMax

/-! §8. Radial projection in the middle row of (7.6). A common
Lipschitz bound includes negative radii (clipped at zero) and zero input. -/
namespace Glass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem clip_factor {r u : ℝ} (hr : 0 ≤ r) (hu : r ≤ u) :
    0 ≤ r/u ∧ r/u ≤ 1 ∧ r/u*u = r := by
  rcases (hr.trans hu).eq_or_lt with h|h
  · have he : r = 0 := le_antisymm (hu.trans h.ge) hr
    simp [he]
  exact ⟨div_nonneg hr h.le, (div_le_one h).mpr hu, div_mul_cancel₀ _ h.ne'⟩

theorem clipBall_point (R : ℝ) (x y : E) :
    ‖clipBall R x - clipBall R y‖ ≤ 2*‖x-y‖ := by
  let r := max R 0
  let u := max r ‖x‖
  let v := max r ‖y‖
  have hr : 0 ≤ r := le_max_right _ _
  have hu : r ≤ u := le_max_left _ _
  have hv : r ≤ v := le_max_left _ _
  obtain ⟨ha,ha',hax⟩ := clip_factor hr hu
  obtain ⟨_,_,hby⟩ := clip_factor hr hv
  have hdiff : |v-u| ≤ ‖x-y‖ := by
    rw [abs_sub_comm]
    exact (abs_max_sub_max_le_max r ‖x‖ r ‖y‖).trans
      (max_le (by simp) (abs_norm_sub_norm_le x y))
  change ‖(r/u) • x - (r/v) • y‖ ≤ _
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((r/u) • y) _).trans (add_le_add ?_ ?_)
  · rw [← smul_sub,norm_smul,Real.norm_of_nonneg ha]
    exact mul_le_of_le_one_left (norm_nonneg _) ha'
  · rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ |r/u-r/v| * v := mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
      _ = |(r/u-r/v)*v| := by rw [abs_mul,abs_of_nonneg (hr.trans hv)]
      _ = |r/u * (v-u)| := by rw [sub_mul,mul_sub,hax,hby]
      _ ≤ ‖x-y‖ := by
        rw [abs_mul,abs_of_nonneg ha]
        exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans hdiff

theorem clipBall_radius (R S : ℝ) (x : E) :
    ‖clipBall R x - clipBall S x‖ ≤ |R-S| := by
  have he : ‖clipBall R x - clipBall S x‖ = |‖clipBall R x‖ - ‖clipBall S x‖| := by
    have h (a : ℝ) := (clip_factor (le_max_right a (0:ℝ))
      (le_max_left (max a 0) ‖x‖)).1
    rw [clipBall,clipBall,← sub_smul,norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,
      Real.norm_of_nonneg (h R),Real.norm_of_nonneg (h S),← sub_mul,abs_mul,
      abs_of_nonneg (norm_nonneg x)]
  rw [he,clipBall_norm,clipBall_norm]
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  exact max_le ((abs_max_sub_max_le_max _ _ _ _).trans
    (max_le le_rfl (by simp))) (by simp)

theorem clipBall_lipschitz (R S : ℝ) (x y : E) :
    ‖clipBall R x - clipBall S y‖ ≤ 2*‖x-y‖ + |R-S| :=
  (norm_sub_le_norm_sub_add_norm_sub _ (clipBall R y) _).trans
    (add_le_add (clipBall_point R x y) (clipBall_radius R S y))

theorem clipBall_half_norm {F : Type*} [NormedAddCommGroup F] (B C : F) (x y : E) :
    ‖clipBall (‖B‖/2) x - clipBall (‖C‖/2) y‖ ≤ 2*‖x-y‖ + ‖B-C‖/2 := by
  refine (clipBall_lipschitz _ _ _ _).trans (add_le_add le_rfl ?_)
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le B C) (by norm_num)

end Glass
