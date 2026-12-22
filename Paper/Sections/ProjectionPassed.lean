import Paper.Sections.PassedDichotomy
import Paper.Sections.MeshProjection

/-! §9.2. The same costs computed from the trajectories are used for
the passage test in every cell and for the terminal weight sum. -/
open Set MeasureTheory
namespace Glass
variable {ι : Type} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N n : ℕ} {H C V A M : ℝ} {W : Fin (10*N) → ℕ → ℝ}
    {R : Fin (10*N) → ι → ℝ → ℝ → ℝ} {D : Fin (10*N) → ι → ℝ → ℝ → E}

/-- No projection alternative is assumed. Each earlier passage supplies a
radius estimate, and the unassigned last generation only supplies a cost. -/
theorem projection_passed {T : Type*} {z : T} {y : Fin (10*N) → ℝ}
    {Y : Fin (10*N) → ℕ → T → ℝ → ℝ} {F : Fin (10*N) → T → ℝ → ℝ}
    (a : TrialBand ι .a H) (hN : 0 < N) (hn : 1 ≤ n) (hH : 0 ≤ H)
    (ha : a.total H ≤ 2*V) (hC : 0 ≤ C)
    (hW : ∀ r, 0 ≤ W r n) (hs : (∑ r, W r n) ≤ A*M^2)
    (hr : ∀ r l t x, 0 ≤ R r l t x)
    (hm : ∀ r l, Measurable (fun z : ℝ × ℝ => R r l z.1 z.2))
    (hd : ∀ r l, Measurable (fun z : ℝ × ℝ => ‖D r l z.1 z.2‖))
    (hf : ∀ r, ContinuousOn (F r z) (Icc 0 H))
    (hw : ∀ r, ∀ j < n, W r (j+1) = cellCost j H (y r) (meshWidth 0 N) (Y r j) (F r) z)
    (hcost : ∀ r, ∀ x ∈ meshCell 0 N r.val, ∀ t ∈ Ioo 0 H, ∀ l,
      ‖D r l t x‖ ≤ C*a.labelDensity t x l*F r z t)
    (hpaid : ∀ r, ∀ x ∈ meshCell 0 N r.val, ∀ t ∈ Ioo 0 H, ∀ l,
      0 < a.labelDensity t x l → ∀ j, 1 ≤ j → j < n → Y r j z t < y r - meshWidth 0 N →
      C*a.labelDensity t x l*W r j / meshWidth 0 N ≤ R r l t x) :
    (∑ r, ∫ t in Ioo 0 H, ∫ x in meshCell 0 N r.val, projectionTotal (R r) (D r) t x) ≤
      C*4*A*V*M^2 := by
  refine mesh_projection_measurable (W := fun r => W r n) a hN hH ha hC hW hs hr hm hd ?_
  intro r x hx t ht l
  have ht' := Ioo_subset_Icc_self ht
  have hq := a.density_pos ht' x l
  refine passed_dichotomy_cost (Y := Y r) (F := F r) (z := z) (y := y r) (W := W r)
    hn ht' (mesh_width_pos 0 hN) hC hq (hf r) (hw r) (hcost r x hx t ht l) ?_
  rcases hq.eq_or_lt with hz|hp
  · intro j _ _ _
    simpa only [← hz,mul_zero,zero_mul,zero_div] using hr r l t x
  exact hpaid r x hx t ht l hp

end Glass
