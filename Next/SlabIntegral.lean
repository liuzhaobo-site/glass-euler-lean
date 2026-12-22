import Next.SlabDirections

open Set MeasureTheory
namespace Glass
variable {L T : ℝ} {φ : Test}

theorem slab_subset {l r : ℝ} (hr : Icc l r ⊆ Icc (0:ℝ) T) (ho : l ≤ r) :
    Ioo l r ×ˢ Ioo (0:ℝ) L ⊆ strip L T :=
  Set.prod_mono (Ioo_subset_Ioo (hr (left_mem_Icc.mpr ho)).1 (hr (right_mem_Icc.mpr ho)).2)
    (Subset.refl _)

theorem slab_front_integral (hφ : IsTest L T φ) {l r : ℝ}
    (hr : Icc l r ⊆ Icc (0:ℝ) T) (ho : l ≤ r) (s a E Q : ℝ) :
    (∫ z in Ioo l r ×ˢ Ioo (0:ℝ) L, front s a z.1 z.2 *
      (E * fderiv ℝ φ z (1,0) + Q * fderiv ℝ φ z (0,1))) =
      E * ((∫ x in Ioo (0:ℝ) L, front s a r x * φ (r,x)) -
        (∫ x in Ioo (0:ℝ) L, front s a l x * φ (l,x))) +
      (Q - s*E) * ∫ t in Ioo l r, φ (t,a+s*t) := by
  let b := min a (-(|s| * T))
  have hb : b ≤ a := min_le_left _ _
  have hl (t : ℝ) (ht : t ∈ Icc l r) : b + s*t ≤ 0 := by
    have hu : s*t ≤ |s| * T := mul_le_mul (le_abs_self _) (hr ht).2 (hr ht).1 (abs_nonneg _)
    exact (add_le_add (min_le_right a (-(|s| * T))) hu).trans_eq (neg_add_cancel _)
  have hi := (front_dir_integrable hφ s a (1,s)).mono_set (slab_subset hr ho) |>.const_mul E
  have hj := (front_dir_integrable hφ s a (0,1)).mono_set (slab_subset hr ho) |>.const_mul (Q-s*E)
  have he (z : ℝ × ℝ) : fderiv ℝ φ z (1,s) =
      fderiv ℝ φ z (1,0) + s * fderiv ℝ φ z (0,1) := by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  calc
    _ = ∫ z in Ioo l r ×ˢ Ioo (0:ℝ) L, E * (front s a z.1 z.2 * fderiv ℝ φ z (1,s)) +
        (Q-s*E) * (front s a z.1 z.2 * fderiv ℝ φ z (0,1)) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [he z]
      ring
    _ = _ := by
      rw [integral_add hi hj,integral_const_mul,integral_const_mul,
        slab_tangent hφ hr ho hb hl, slab_normal hφ hr ho hb hl]

end Glass

