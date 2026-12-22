import Paper.Sections.LieDefs

noncomputable section
open Real
namespace Glass
variable {γ ε : ℝ}

theorem exprel_mul (x : ℝ) : x * exprelG x = exp x - 1 := by
  simpa [exprelG,smul_eq_mul] using sub_smul_dslope exp 0 x

theorem exprel_neg (x : ℝ) : exprelG (-x) = exprelG x / exp x := by
  by_cases hx : x = 0
  · simp [hx]
  apply mul_left_cancel₀ (neg_ne_zero.mpr hx)
  rw [exprel_mul,exp_neg,neg_mul,← mul_div_assoc,exprel_mul]
  field_simp
  ring

theorem field_base (hg : 1 < γ) (ε : ℝ) :
    shockFieldS γ ε 0 = 0 ∧ shockFieldV γ ε 0 = -1 := by
  have hs : exprelG 0 = 1 := by simp [exprelG,dslope_same]
  simp [shockFieldS,shockFieldV,gasLogH,dslope_same,(jump_deriv hg 0).deriv,hs]

theorem fieldS_mul (γ ε m : ℝ) : m * shockFieldS γ ε m = -ε * jump γ m := by
  have h : m * dslope (jump γ) 0 m = jump γ m := by
    simpa [smul_eq_mul] using sub_smul_dslope (jump γ) 0 m
  rw [shockFieldS,mul_left_comm,h]

theorem fieldS_even (hg : 1 < γ) (ε m : ℝ) : shockFieldS γ ε (-m) = shockFieldS γ ε m := by
  by_cases h : m = 0
  · simp [h]
  apply mul_left_cancel₀ (neg_ne_zero.mpr h)
  rw [fieldS_mul,jump_neg hg,neg_mul m,fieldS_mul]
  ring

theorem field_exponents (hg : 1 < γ) (he : ε = -1 ∨ ε = 1) (m : ℝ) :
    m * shockFieldS γ ε m = jump γ (-ε*m) ∧
    m * (alpha γ*(-ε)+beta γ*shockFieldS γ ε m) = gasLogH γ (-ε*m) := by
  have h : m * shockFieldS γ ε m = jump γ (-ε*m) := by
    rw [fieldS_mul]
    rcases he with rfl|rfl <;> simp [jump_neg hg]
  exact ⟨h,by rw [gasLogH,←h];ring⟩

theorem fieldV_mul (γ : ℝ) (he : ε = -1 ∨ ε = 1) (m : ℝ)
    (hn : exprelG (gasLogH γ (-ε*m)) ≠ 0) :
    m * shockFieldV γ ε m * exprelG (gasLogH γ (-ε*m)) =
      ε * (exp (-ε*m) - 1) / chi γ (-ε*m) := by
  change m * ((-exprelG (-ε*m)) / chi γ (-ε*m) / _) * _ = _
  rw [mul_assoc,div_mul_cancel₀ _ hn,← exprel_mul]
  rcases he with rfl|rfl <;> ring

theorem fieldV_even_of (hg : 1 < γ) (ε m : ℝ)
    (h : ∀ b, exp (gasLogH γ b) = exp b * chi γ (-b) / chi γ b) :
    shockFieldV γ ε (-m) = shockFieldV γ ε m := by
  have hz (x : ℝ) : gasLogH γ (-x) = -gasLogH γ x := by
    rw [gasLogH,gasLogH,jump_neg hg]
    ring
  simp only [shockFieldV,mul_neg,hz,exprel_neg,h]
  generalize -ε*m = b
  have hh := (chi_pos hg b).ne'
  have hh' := (chi_pos hg (-b)).ne'
  rw [div_div_eq_mul_div]
  field_simp

end Glass
