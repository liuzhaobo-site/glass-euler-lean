import Paper.Sections.Blend

open Set Finset
namespace Glass

/-- Superadditivity for a finite family of incident shock moduli.
The smooth extension of the entropy increment per unit strength
lets us include zero moduli without any division. -/
theorem sum_jump_le {γ : ℝ} (hg : 1 < γ) {ι : Type*} (s : Finset ι) (l : ι → ℝ)
    (hl : ∀ i ∈ s, 0 ≤ l i) (hL : (∑ i ∈ s, l i) ≤ 1/2) :
    (∑ i ∈ s, jump γ (l i)) ≤ jump γ (∑ i ∈ s, l i) := by
  have hd : Differentiable ℝ (shockFieldS γ (-1)) :=
    (shockFieldS_smooth hg (-1)).differentiable (by simp)
  have hmono : MonotoneOn (shockFieldS γ (-1)) (Icc (0:ℝ) (1/2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuous.continuousOn
      hd.differentiableOn (fun _ hx => (a_field_bounds hg (interior_subset hx)).2.1)
  have he (x : ℝ) : jump γ x = x * shockFieldS γ (-1) x := by
    rw [fieldS_mul,neg_neg,one_mul]
  rw [he (∑ i ∈ s, l i),sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hb : l i ≤ ∑ j ∈ s, l j := single_le_sum hl hi
  rw [he (l i)]
  exact mul_le_mul_of_nonneg_left (hmono ⟨hl i hi,hb.trans hL⟩
    ⟨sum_nonneg hl,hL⟩ hb) (hl i hi)

/-- Entropy weight lost at a vertex is controlled by the lost modulus,
including a stopping vertex with zero outgoing shock strength. -/
theorem jump_drop {γ R : ℝ} (hg : 1 < γ) (hR : R ≤ 1/2)
    {ι : Type*} (s : Finset ι) (l : ι → ℝ) (hl : ∀ i ∈ s, 0 ≤ l i)
    (hL : (∑ i ∈ s, l i) ≤ R) {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ R) :
    (∑ i ∈ s, jump γ (l i)) - jump γ m ≤
      2 * shockCoeff γ * R^2 * max ((∑ i ∈ s, l i)-m) 0 := by
  refine (sub_le_sub (sum_jump_le hg s l hl (hL.trans hR))
    (le_refl (jump γ m))).trans ?_
  rcases le_total (∑ i ∈ s, l i) m with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),mul_zero]
    exact sub_nonpos.mpr ((jump_strictMono hg).monotone h)
  rw [max_eq_left (sub_nonneg.mpr h)]
  have hd : Differentiable ℝ (jump γ) := fun x => (jump_deriv hg x).differentiableAt
  refine (convex_Icc (0:ℝ) R).image_sub_le_mul_sub_of_deriv_le
    hd.continuous.continuousOn hd.differentiableOn ?_ m ⟨hm,hm'⟩ _ ⟨sum_nonneg hl,hL⟩ h
  intro x hx
  have hx' : x ∈ Icc (0:ℝ) R := interior_subset hx
  exact (jump_deriv_bounds hg hx'.1 (hx'.2.trans hR)).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx'.1 hx'.2 2)
      (mul_nonneg zero_le_two (shockCoeff_pos hg).le))

end Glass
