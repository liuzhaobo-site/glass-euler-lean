import Paper.Sections.FirstPassed

/-! §9.2. One label in one cell. The test for using W_j concerns
the preceding generation, whereas the radius after passage uses j itself. -/
open Set
namespace Glass

variable {E : Type*} [NormedAddCommGroup E] {D : E} {C q R w H y t : ℝ}
    {n : ℕ} {Y : ℕ → ℝ → ℝ} {W : ℕ → ℝ}

private theorem passed_choice {j : ℕ}
    (hj : 1 ≤ j) (hu : j ≤ n) (hp : j = n ∨ Y j t < y-w)
    (hd : ‖D‖ ≤ C*q*W j/w)
    (hr : ∀ k, 1 ≤ k → k < n → Y k t < y-w → C*q*W k/w ≤ R) :
    ‖D‖ ≤ R ∨ ‖D‖ ≤ C*q*W n/w := by
  rcases hu.eq_or_lt with he|he
  · exact Or.inr (he ▸ hd)
  exact Or.inl (hd.trans (hr j hj he (hp.resolve_left he.ne)))

/-- The argument uses only the pointwise implication furnished by each
allowed cost interval. No positivity of D or lower bound on W is needed. -/
theorem passed_dichotomy (hn : 1 ≤ n) (ht : t ∈ Icc 0 H)
    (hcost : ∀ k < n, t ∈ chargeTimes k H y w (Y k) → ‖D‖ ≤ C*q*W (k+1)/w)
    (hr : ∀ j, 1 ≤ j → j < n → Y j t < y-w → C*q*W j/w ≤ R) :
    ‖D‖ ≤ R ∨ ‖D‖ ≤ C*q*W n/w := by
  obtain ⟨j,hj,hu,hp,hs,_⟩ := first_passed hn Y y w ht
  have hd := hcost (j-1) (by omega) hs
  rw [Nat.sub_add_cancel hj] at hd
  exact passed_choice hj hu hp hd hr

/-- With (9.2) supplied, a local bound using the instantaneous density
suffices. Generation zero has no time restriction. -/
theorem passed_dichotomy_cost {T : Type*} {Y : ℕ → T → ℝ → ℝ} {F : T → ℝ → ℝ} {z : T}
    (hn : 1 ≤ n) (ht : t ∈ Icc 0 H) (hw : 0 < w)
    (hc : 0 ≤ C) (hq : 0 ≤ q) (hf : ContinuousOn (F z) (Icc 0 H))
    (hW : ∀ k < n, W (k+1) = cellCost k H y w (Y k) F z)
    (hd : ‖D‖ ≤ C*q*F z t)
    (hr : ∀ j, 1 ≤ j → j < n → Y j z t < y-w → C*q*W j/w ≤ R) :
    ‖D‖ ≤ R ∨ ‖D‖ ≤ C*q*W n/w := by
  obtain ⟨j,hj,hu,hp,_,_,hs⟩ :=
    first_passed_cost hn Y (fun _ => F) z y hw ht (fun _ _ => hf)
  have h := hW (j-1) (by omega)
  rw [Nat.sub_add_cancel hj] at h
  have he : F z t ≤ W j/w := h.symm ▸ hs
  exact passed_choice (Y := fun k => Y k z) hj hu hp
    ((hd.trans (mul_le_mul_of_nonneg_left he (mul_nonneg hc hq))).trans_eq
      (mul_div_assoc _ _ _).symm) hr

/-- Applied to the actual correction q_l • D_I. The size estimate on
D_I is independent of q_l, and the claim includes q_l = 0. -/
theorem passed_dichotomy_smul [NormedSpace ℝ E] {d : E} {F : ℝ → ℝ}
    (hn : 1 ≤ n) (ht : t ∈ Icc 0 H) (hw : 0 < w)
    (hc : 0 ≤ C) (hq : 0 ≤ q) (hf : ContinuousOn F (Icc 0 H))
    (hW : ∀ k < n, W (k+1) = cellCost k H y w (fun _ : Unit => Y k) (fun _ => F) ())
    (hd : ‖d‖ ≤ C*F t) (hr : ∀ j, 1 ≤ j → j < n → Y j t < y-w → C*q*W j/w ≤ R) :
    ‖q • d‖ ≤ R ∨ ‖q • d‖ ≤ C*q*W n/w := by
  refine passed_dichotomy_cost (Y := fun k _ => Y k) (F := fun _ => F) (z := ())
    (y := y) hn ht hw hc hq hf hW ?_ hr
  rw [norm_smul,Real.norm_of_nonneg hq]
  exact (mul_le_mul_of_nonneg_left hd hq).trans_eq (by ring)

end Glass
