import Paper.Sections.VerticalCost
import Paper.Sections.ProjectionCost

/-! §9.2. Time-first projection estimate on the actual fine cells.
All densities in the labelwise alternative belong to the a band. -/
open Set MeasureTheory
namespace Glass
variable {ι : Type} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {H C V A M : ℝ} {W : Fin (10*N) → ℝ}
    {R : Fin (10*N) → ι → ℝ → ℝ → ℝ} {D : Fin (10*N) → ι → ℝ → ℝ → E}

theorem mesh_projection (a : TrialBand ι .a H) (hN : 0 < N) (hH : 0 ≤ H)
    (ha : a.total H ≤ 2*V) (hC : 0 ≤ C) (hW : ∀ r, 0 ≤ W r) (hs : ∑ r, W r ≤ A*M^2)
    (hm : ∀ r, AEStronglyMeasurable (fun z : ℝ × ℝ => projectionTotal (R r) (D r) z.2 z.1)
      ((volume.restrict (meshCell 0 N r.val)).prod (volume.restrict (Ioo 0 H))))
    (hb : ∀ r, ∀ x ∈ meshCell 0 N r.val, ∀ t ∈ Ioo 0 H, ∀ l, 0 ≤ R r l t x ∧
      (‖D r l t x‖ ≤ R r l t x ∨
        ‖D r l t x‖ ≤ C*a.labelDensity t x l*W r / meshWidth 0 N)) :
    (∑ r, ∫ t in Ioo 0 H, ∫ x in meshCell 0 N r.val, projectionTotal (R r) (D r) t x) ≤
      C*4*A*V*M^2 := by
  have hv : 0 ≤ V := by linarith only [a.nonneg_total (right_mem_Icc.mpr hH),ha]
  have hw := mesh_width_pos 0 hN
  obtain ⟨he,hu⟩ := projection_cost (I := fun r : Fin (10*N) => meshCell 0 N r.val)
    (Q := bandDensity a.X a.m a.φ) (R := R) (D := D)
    (fun _ => measurableSet_Icc) (fun r => meshCell_volume hN r.val)
    hw hC (by norm_num : (0:ℝ) ≤ 4) hv hW hs (fun _ x _ => a.vertical_cost hH ha x) hm
    (fun r x hx t ht => projectionTotal_density (q := a.labelDensity t x)
      (fun l => (hb r x hx t ht l).1) hw hC (hW r)
      (a.density_pos (Ioo_subset_Icc_self ht) x) le_rfl (fun l => (hb r x hx t ht l).2))
  exact he.symm.trans_le hu

theorem mesh_projection_measurable (a : TrialBand ι .a H) (hN : 0 < N) (hH : 0 ≤ H)
    (ha : a.total H ≤ 2*V) (hC : 0 ≤ C) (hW : ∀ r, 0 ≤ W r) (hs : ∑ r, W r ≤ A*M^2)
    (hr : ∀ r l t x, 0 ≤ R r l t x)
    (hm : ∀ r l, Measurable (fun z : ℝ × ℝ => R r l z.1 z.2))
    (hd : ∀ r l, Measurable (fun z : ℝ × ℝ => ‖D r l z.1 z.2‖))
    (hb : ∀ r, ∀ x ∈ meshCell 0 N r.val, ∀ t ∈ Ioo 0 H, ∀ l,
      ‖D r l t x‖ ≤ R r l t x ∨
        ‖D r l t x‖ ≤ C*a.labelDensity t x l*W r / meshWidth 0 N) :
    (∑ r, ∫ t in Ioo 0 H, ∫ x in meshCell 0 N r.val, projectionTotal (R r) (D r) t x) ≤
      C*4*A*V*M^2 :=
  mesh_projection a hN hH ha hC hW hs
    (fun r => (projectionTotal_measurable (hr r) (fun l => (hm r l).comp measurable_swap)
      (fun l => (hd r l).comp measurable_swap)).aestronglyMeasurable)
    (fun r x hx t ht l => ⟨hr r l t x,hb r x hx t ht l⟩)

end Glass
