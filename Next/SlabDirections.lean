import Next.SlabFront

open Set MeasureTheory
namespace Glass
variable {L T : ℝ} {φ : Test}

/-- Slab extension of the moving-front integral. Its boundary terms are
nonzero at internal event times. -/
theorem slab_tangent (hφ : IsTest L T φ) {s a b l r : ℝ}
    (hlr : Icc l r ⊆ Icc (0:ℝ) T) (ho : l ≤ r)
    (hb : b ≤ a) (hl : ∀ t ∈ Icc l r, b + s*t ≤ 0) :
    (∫ z in Ioo l r ×ˢ Ioo (0:ℝ) L, front s a z.1 z.2 * fderiv ℝ φ z (1,s)) =
      (∫ x in Ioo (0:ℝ) L, front s a r x * φ (r,x)) -
      (∫ x in Ioo (0:ℝ) L, front s a l x * φ (l,x)) := by
  rw [slab_change hφ hlr ho hb hl,front_section hφ hb (hl r (right_mem_Icc.mpr ho)),
    front_section hφ hb (hl l (left_mem_Icc.mpr ho))]
  let F := fun z : ℝ × ℝ => fderiv ℝ φ (z.1,z.2+s*z.1) (1,s)
  have hd : Continuous (fun z => fderiv ℝ φ z (1,s)) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc : Continuous F :=
    hd.comp (continuous_fst.prodMk (continuous_snd.add (continuous_const.mul continuous_fst)))
  have hi : Integrable F ((volume.restrict (Ioo l r)).prod (volume.restrict (Ioo b a))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [integral_integral_swap (f := fun t y => F (t,y)) hi]
  have hz (y : ℝ) : (∫ t in Ioo l r, F (t,y)) = φ (r,y+s*r) - φ (l,y+s*l) := by
    have hcont : Continuous (fun t => F (t,y)) := hc.comp (continuous_id.prodMk continuous_const)
    have hf (t : ℝ) : HasDerivAt (fun r => φ (r,y+s*r)) (F (t,y)) t := by
      have hm : HasDerivAt (fun r => y+s*r) s t := by
        simpa using (((hasDerivAt_id' t).const_mul s).const_add y)
      exact (hφ.1.differentiable (by simp) (t,y+s*t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk hm)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ho,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
        (hcont.intervalIntegrable _ _)]
  have hint (t : ℝ) : IntegrableOn (fun y => φ (t,y+s*t)) (Ioo b a) := by
    have hcont : Continuous (fun y => φ (t,y+s*t)) :=
      hφ.1.continuous.comp (continuous_const.prodMk (continuous_id.add continuous_const))
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [← integral_sub (hint r) (hint l)]
  exact integral_congr_ae (ae_of_all _ hz)

theorem slab_normal (hφ : IsTest L T φ) {s a b l r : ℝ}
    (hlr : Icc l r ⊆ Icc (0:ℝ) T) (ho : l ≤ r)
    (hb : b ≤ a) (hl : ∀ t ∈ Icc l r, b + s*t ≤ 0) :
    (∫ z in Ioo l r ×ˢ Ioo (0:ℝ) L, front s a z.1 z.2 * fderiv ℝ φ z (0,1)) =
      ∫ t in Ioo l r, φ (t,a+s*t) := by
  rw [slab_change hφ hlr ho hb hl]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hd : Continuous (fun z => fderiv ℝ φ z (0,1)) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc : Continuous (fun y => fderiv ℝ φ (t,y+s*t) (0,1)) :=
    hd.comp (continuous_const.prodMk (continuous_id.add continuous_const))
  have hf (y : ℝ) : HasDerivAt (fun r => φ (t,r+s*t)) (fderiv ℝ φ (t,y+s*t) (0,1)) y :=
    (hφ.1.differentiable (by simp) (t,y+s*t)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y t).prodMk ((hasDerivAt_id' y).add_const (s*t)))
  have hz : φ (t,b+s*t) = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (not_lt.mpr (hl t (Ioo_subset_Icc_self ht))) (hφ.2.2 h).2.1)
  change (∫ y in Ioo b a, fderiv ℝ φ (t,y+s*t) (0,1)) = φ (t,a+s*t)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hf y)
      (hc.intervalIntegrable _ _),hz,sub_zero]

end Glass

