import Next.SlabRow

open Set MeasureTheory
namespace Glass

theorem slab_sum_integrable {ι : Type*} [Fintype ι] {L T : ℝ} {φ : Test}
    (hφ : IsTest L T φ) {l r : ℝ} (hr : Icc l r ⊆ Icc (0:ℝ) T) (ho : l ≤ r)
    (c d : ℝ) (e q s a : ι → ℝ) :
    IntegrableOn (fun z : ℝ × ℝ =>
      slabSum c e s a z.1 z.2 * fderiv ℝ φ z (1,0) +
      slabSum d q s a z.1 z.2 * fderiv ℝ φ z (0,1)) (Ioo l r ×ˢ Ioo (0:ℝ) L) := by
  let F := fun (i : ι) (z : ℝ × ℝ) => front (s i) (a i) z.1 z.2 *
    (e i * fderiv ℝ φ z (1,0) + q i * fderiv ℝ φ z (0,1))
  have hi := (slab_constant hφ hr ho c d).1
  have hj (i : ι) (_ : i ∈ Finset.univ) :
      IntegrableOn (F i) (Ioo l r ×ˢ Ioo (0:ℝ) L) :=
    (front_integrable hφ _ _ _ _).mono_set (slab_subset hr ho)
  refine (hi.integrable.add (integrable_finsetSum _ hj)).congr ?_
  filter_upwards with z
  symm
  simp only [Pi.add_apply,slabSum,add_mul,Finset.sum_mul]
  rw [add_add_add_comm]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold F; ring

/-- The exceptional set in space may depend on the time slice. -/
theorem slab_congr {F G : ℝ × ℝ → ℝ} {l r L : ℝ}
    (hf : IntegrableOn F (Ioo l r ×ˢ Ioo 0 L))
    (hg : IntegrableOn G (Ioo l r ×ˢ Ioo 0 L))
    (he : ∀ t ∈ Ioo l r, ∀ᵐ x ∂dx L, F (t,x) = G (t,x)) :
    (∫ z in Ioo l r ×ˢ Ioo 0 L, F z) = ∫ z in Ioo l r ×ˢ Ioo 0 L, G z := by
  rw [Measure.volume_eq_prod] at hf hg ⊢
  rw [setIntegral_prod _ hf,setIntegral_prod _ hg]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  exact integral_congr_ae (he t ht)

end Glass
