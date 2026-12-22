import Next.SlabConstant

open Set MeasureTheory
namespace Glass

noncomputable def slabSum {ι : Type*} [Fintype ι] (c : ℝ)
    (d s a : ι → ℝ) (t x : ℝ) := c + ∑ i, d i * front (s i) (a i) t x

variable {ι : Type*} [Fintype ι] {L T : ℝ} {φ : Test}

theorem slab_section (hφ : IsTest L T φ) (c : ℝ) (d s a : ι → ℝ) (t : ℝ) :
    (∫ x in Ioo (0:ℝ) L, slabSum c d s a t x * φ (t,x)) =
    c * (∫ x in Ioo (0:ℝ) L, φ (t,x)) +
      ∑ i, d i * ∫ x in Ioo (0:ℝ) L, front (s i) (a i) t x * φ (t,x) := by
  have hi (i : ι) (_ : i ∈ Finset.univ) :=
    (front_section_integrable hφ (s i) (a i) t).const_mul (d i)
  have hc : Continuous (fun x => φ (t,x)) :=
    hφ.1.continuous.comp (continuous_const.prodMk continuous_id)
  have hj : IntegrableOn (fun x => φ (t,x)) (Ioo (0:ℝ) L) :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  simp only [slabSum,add_mul,Finset.sum_mul,mul_assoc]
  rw [integral_add (hj.const_mul c) (integrable_finsetSum _ hi),integral_const_mul,
    integral_finsetSum _ hi]
  simp only [integral_const_mul]

theorem slab_row_integral (hφ : IsTest L T φ) {l r : ℝ}
    (hr : Icc l r ⊆ Icc (0:ℝ) T) (ho : l ≤ r) (c d : ℝ) (e q s a : ι → ℝ) :
    (∫ z in Ioo l r ×ˢ Ioo (0:ℝ) L,
      slabSum c e s a z.1 z.2 * fderiv ℝ φ z (1,0) +
      slabSum d q s a z.1 z.2 * fderiv ℝ φ z (0,1)) =
      (∫ x in Ioo (0:ℝ) L, slabSum c e s a r x * φ (r,x)) -
      (∫ x in Ioo (0:ℝ) L, slabSum c e s a l x * φ (l,x)) +
      ∑ i, (q i - s i * e i) * ∫ t in Ioo l r, φ (t,a i+s i*t) := by
  obtain ⟨hi,he⟩ := slab_constant hφ hr ho c d
  let F := fun (i : ι) (z : ℝ × ℝ) => front (s i) (a i) z.1 z.2 *
    (e i * fderiv ℝ φ z (1,0) + q i * fderiv ℝ φ z (0,1))
  have hj (i : ι) (_ : i ∈ Finset.univ) :
      IntegrableOn (F i) (Ioo l r ×ˢ Ioo (0:ℝ) L) :=
    (front_integrable hφ _ _ _ _).mono_set (slab_subset hr ho)
  calc
    _ = ∫ z in Ioo l r ×ˢ Ioo (0:ℝ) L,
        (c * fderiv ℝ φ z (1,0) + d * fderiv ℝ φ z (0,1)) + ∑ i, F i z := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [slabSum,add_mul,Finset.sum_mul]
      rw [add_add_add_comm]
      congr 1
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold F; ring
    _ = _ := by
      rw [integral_add hi (integrable_finsetSum _ hj),integral_finsetSum _ hj,he,
        slab_section hφ,slab_section hφ]
      simp only [F,slab_front_integral hφ hr ho,Finset.sum_add_distrib,
        mul_sub,Finset.sum_sub_distrib]
      ring

end Glass

