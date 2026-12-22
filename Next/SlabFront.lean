import Paper.Sections.FrontIntegral

/-! Front testing on a time slab. The test can be nonzero at the
two time endpoints, so we also record the spatial section formula. -/
open Set MeasureTheory
namespace Glass

variable {L T : ℝ} {φ : Test}

private theorem front_section_of_support {s a b t : ℝ} (hb : b ≤ a) (hl : b+s*t ≤ 0)
    (g : ℝ → ℝ) (hg : ∀ x, x ∉ Ioo 0 L → g x = 0) :
    (∫ x in Ioo (0:ℝ) L, front s a t x * g x) = ∫ y in Ioo b a, g (y+s*t) := by
  let F := fun x => front s a t x * g x
  have hz (x : ℝ) (hx : x ∉ Ioo 0 L) : F x = 0 := by
    unfold F
    rw [hg x hx,mul_zero]
  have hz' (x : ℝ) (hx : x ∉ Ioo (b+s*t) (a+s*t)) : F x = 0 := by
    by_cases h : x < a+s*t
    · exact hz x (fun hy => hx ⟨hl.trans_lt hy.1,h⟩)
    · simp only [F,front,ite_eq_right h,zero_mul]
  change (∫ x in Ioo (0:ℝ) L, F x) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz']
  calc
    _ = ∫ x in Ioo (b+s*t) (a+s*t), g x := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      simp only [F,front,ite_eq_left hx.2,one_mul]
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (add_le_add_left hb (s*t)),
        ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hb]
      exact (intervalIntegral.integral_comp_add_right g (s*t)).symm

theorem front_section (hφ : IsTest L T φ) {s a b t : ℝ} (hb : b ≤ a) (hl : b+s*t ≤ 0) :
    (∫ x in Ioo (0:ℝ) L, front s a t x * φ (t,x)) = ∫ y in Ioo b a, φ (t,y+s*t) := by
  refine front_section_of_support hb hl (fun x => φ (t,x)) ?_
  exact fun _ hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h).2)

theorem slab_change (hφ : IsTest L T φ) {s a b l r : ℝ} (hlr : Icc l r ⊆ Icc (0:ℝ) T)
    (ho : l ≤ r) (hb : b ≤ a) (hl : ∀ t ∈ Icc l r, b+s*t ≤ 0) (v : ℝ × ℝ) :
    (∫ z in Ioo l r ×ˢ Ioo (0:ℝ) L, front s a z.1 z.2 * fderiv ℝ φ z v) =
      ∫ t in Ioo l r, ∫ y in Ioo b a, fderiv ℝ φ (t,y+s*t) v := by
  have hs : Ioo l r ⊆ Ioo (0:ℝ) T := Ioo_subset_Ioo
    (hlr (left_mem_Icc.mpr ho)).1 (hlr (right_mem_Icc.mpr ho)).2
  have hi := (front_dir_integrable hφ s a v).mono_set
    (show Ioo l r ×ˢ Ioo (0:ℝ) L ⊆ strip L T from Set.prod_mono hs (Subset.refl _))
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  refine front_section_of_support hb (hl t (Ioo_subset_Icc_self ht))
    (fun x => fderiv ℝ φ (t,x) v) ?_
  intro x hx
  have hz : (t,x) ∉ tsupport φ := fun h => hx (hφ.2.2 h).2
  rw [fderiv_of_notMem_tsupport ℝ hz,zero_apply]

end Glass
