import Paper.Sections.EntryNorm

/-! §9.1. Delete the earlier targets from the total entry mass.
The remainder enters the estimate with its ℓ¹ norm and coefficient one. -/
noncomputable section
open Set Real Finset
namespace Glass

variable {ι G α : Type*} [Fintype ι] [Fintype G] [Fintype α] [DecidableEq G]

omit [DecidableEq G] in
theorem norm_remainder (x y : G → ℝ) (h : ∀ i, y i ≤ x i) :
    √(∑ i, (x i)^2) ≤ ((∑ i, x i) - ∑ i, y i) + √(∑ i, (y i)^2) := by
  let X := √(∑ i, (x i)^2)
  let Y := √(∑ i, (y i)^2)
  have hx : 0 ≤ X := sqrt_nonneg _
  have hy : 0 ≤ Y := sqrt_nonneg _
  have hxy : ∑ i, y i ≤ ∑ i, x i := sum_le_sum fun i _ => h i
  have bound (z : G → ℝ) (i : G) : z i ≤ √(∑ k, (z k)^2) := by
    exact (le_abs_self _).trans ((sqrt_sq_eq_abs _).symm.trans_le
      (sqrt_le_sqrt (single_le_sum (f := fun k => (z k)^2)
        (fun k _ => sq_nonneg _) (mem_univ i))))
  have hh : X^2-Y^2 ≤ ((∑ i, x i) - ∑ i, y i)*(X+Y) := by
    unfold X Y
    rw [sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),← sum_sub_distrib,
      ← sum_sub_distrib,sum_mul]
    exact sum_le_sum fun i _ => (sq_sub_sq (x i) (y i)).trans_le
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (add_le_add (bound x i) (bound y i)) (sub_nonneg.mpr (h i)))
  change X ≤ _ + Y
  rcases (add_nonneg hx hy).eq_or_lt with he|hp
  · linarith
  · apply le_of_mul_le_mul_right _ hp
    linarith

theorem entry_remainder (g : ι → G) (m : ι → ℝ) (a : α → ι)
    (hi : Function.Injective a) (hm : ∀ l, 0 ≤ m l) :
    √(∑ u, (entryMass g m u)^2) ≤ ((∑ l, m l) - ∑ q, m (a q)) +
      √(∑ u, (entryMass (g ∘ a) (m ∘ a) u)^2) := by
  classical
  have h (u) : entryMass (g ∘ a) (m ∘ a) u ≤ entryMass g m u := by
    let f := fun l => if g l = u then m l else 0
    change ∑ q, f (a q) ≤ ∑ l, f l
    rw [← sum_image hi.injOn]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro l _ _
    unfold f
    split
    · exact hm l
    · exact le_rfl
  have hs := norm_remainder _ _ h
  have h₁ : ∑ u, entryMass g m u = ∑ l, m l := by
    unfold entryMass
    rw [sum_comm]
    simp
  have h₂ : ∑ u, entryMass (g ∘ a) (m ∘ a) u = ∑ q, m (a q) := by
    unfold entryMass
    rw [sum_comm]
    simp
  rwa [h₁,h₂] at hs

end Glass
