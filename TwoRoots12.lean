import Next.MixedWave
open Real Set
noncomputable section
namespace Glass.Interaction12
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two zeros force a product of the distances to those zeros, whenever
we can bound the change of the derivative along matching segments. -/
theorem two_roots_bound {g d : ℝ → E} {x y L : ℝ}
    (hx : x ≠ 0) (h₀ : g 0 = 0) (h₁ : g x = 0)
    (hder : ∀ t, HasDerivAt g (d t) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖d (t*y)-d (t*x)‖ ≤ L) :
    ‖g y‖ ≤ |y| * L := by
  let G (t : ℝ) := g (t*y)-(y/x) • g (t*x)
  let G' (t : ℝ) := y • (d (t*y)-d (t*x))
  have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt G (G' t) (Icc 0 1) t := by
    have hy : HasDerivAt (fun t : ℝ => t*y) y t := by simpa using (hasDerivAt_id' t).mul_const y
    have hxx : HasDerivAt (fun t : ℝ => t*x) x t := by simpa using (hasDerivAt_id' t).mul_const x
    have h₁' : HasDerivAt (fun t : ℝ => g (t*y)) (y • d (t*y)) t :=
      (hder (t*y)).scomp t hy
    have h₂' : HasDerivAt (fun t : ℝ => g (t*x)) (x • d (t*x)) t :=
      (hder (t*x)).scomp t hxx
    have h := (h₁'.sub (h₂'.const_smul (y/x))).hasDerivWithinAt (s := Icc (0:ℝ) 1)
    have hfun : ((fun t : ℝ => g (t*y))-(y/x) • (fun t => g (t*x))) = G := by funext z; rfl
    rw [hfun] at h
    have he : y • d (t*y)-(y/x) • (x • d (t*x)) = G' t := by
      unfold G'
      rw [smul_sub,smul_smul,div_mul_cancel₀ y hx]
    rw [he] at h
    exact h
  have hb' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖G' t‖ ≤ |y| * L := by
    unfold G'
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb t ht) (abs_nonneg _)
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hg hb' (show (0:ℝ) ∈ Icc 0 1 by norm_num) (show (1:ℝ) ∈ Icc 0 1 by norm_num)
  simpa [G,h₀,h₁] using h
end Glass.Interaction12
