import Paper.Sections.MeanZero

/-! §9.3. Uniform temporal control of the spatial derivative ZR
on the closed physical interval for a fixed trial. -/
open Set
open scoped Matrix.Norms.Operator NNReal
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem product_lip {H : ℝ} {J K : ℝ≥0} {Z R : ℝ → ℝ → GasMatrix}
    (hz : ∀ t ∈ Icc 0 H, Continuous (Z t)) (hr : ∀ t ∈ Icc 0 H, Continuous (R t))
    (hl : ∀ x, LipschitzOnWith J (fun t => Z t x) (Icc 0 H))
    (hk : ∀ x, LipschitzOnWith K (fun t => R t x) (Icc 0 H)) :
    ∃ L : ℝ≥0, ∀ x ∈ Icc (0:ℝ) 1, LipschitzOnWith L (fun t => Z t x * R t x) (Icc 0 H) := by
  have bound {A : ℝ → ℝ → GasMatrix} {C : ℝ≥0}
      (hc : ∀ t ∈ Icc 0 H, Continuous (A t))
      (ha : ∀ x, LipschitzOnWith C (fun t => A t x) (Icc 0 H)) :
      ∃ B : ℝ≥0, ∀ t ∈ Icc 0 H, ∀ x ∈ Icc (0:ℝ) 1, ‖A t x‖ ≤ B := by
    have h : ContinuousOn (Function.uncurry A) (Icc 0 H ×ˢ Icc (0:ℝ) 1) :=
      continuousOn_prod_of_continuousOn_lipschitzOnWith _ C
        (fun t ht => (hc t ht).continuousOn) (fun x _ => ha x)
    obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h
    exact ⟨B.toNNReal,fun t ht x hx => (hB (t,x) ⟨ht,hx⟩).trans (Real.le_coe_toNNReal B)⟩
  obtain ⟨A,hA⟩ := bound hz hl
  obtain ⟨B,hB⟩ := bound hr hk
  refine ⟨J*B+A*K,fun x hx => LipschitzOnWith.of_dist_le_mul ?_⟩
  intro t ht s hs
  refine (dist_triangle _ (Z s x * R t x) _).trans ?_
  have hz' := (hl x).dist_le_mul t ht s hs
  have hr' := (hk x).dist_le_mul t ht s hs
  rw [dist_eq_norm] at hz' hr'
  simp only [dist_eq_norm (Z t x * R t x),dist_eq_norm (Z s x * R t x),
    ← sub_mul,← mul_sub,NNReal.coe_add,NNReal.coe_mul]
  exact (add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul hz' (hB t ht x hx) (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans
    (mul_le_mul (hA s hs x hx) hr' (norm_nonneg _) A.coe_nonneg))).trans_eq (by ring)

end Glass
