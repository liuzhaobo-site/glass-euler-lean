import Paper.Sections.JoinTest
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-! Ordered time slices imply a distributional inequality. The exceptional
spatial null set is allowed to depend on both times. -/
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace Glass

private theorem ordered_forward {L T h : ℝ} {F φ : Test} (hh : 0 < h)
    (hi : IntegrableOn F (strip L T))
    (ha : ∀ t ∈ Ioo 0 (T-h), ∀ᵐ x ∂dx L, F (t+h,x) ≤ F (t,x))
    (hp : IsTest L T φ) (hn : ∀ z, 0 ≤ φ z)
    (hs : ∀ z ∈ tsupport φ, h < z.1) :
    0 ≤ ∫ z in strip L T, F z * ((φ (z + (h,0)) - φ z) / h) := by
  let e : ℝ × ℝ := (h,0)
  have hsub : strip L (T-h) ⊆ strip L T :=
    fun _ hz => ⟨⟨hz.1.1,hz.1.2.trans_le (sub_le_self _ hh.le)⟩,hz.2⟩
  have hz (z : ℝ × ℝ) (hc : z ∉ strip L (T-h)) : φ (z+e) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have hx := hp.2.2 hm
    have hy := hs _ hm
    simp only [strip,mem_prod,mem_Ioo,e,Prod.fst_add,Prod.snd_add,add_zero] at hx hy
    exact hc ⟨⟨by linarith,lt_sub_iff_add_lt.mpr hx.1.2⟩,hx.2⟩
  have hu : (∫ z in strip L T, F z * φ (z+e)) =
      ∫ z in strip L (T-h), F z * φ (z+e) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun z h => mul_eq_zero_of_right _ (hz z (mt (@hsub z) h))),
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun z h => mul_eq_zero_of_right _ (hz z h))]
  have he : MeasurableEmbedding (fun z : ℝ × ℝ => z+e) :=
    (Homeomorph.addRight e).isClosedEmbedding.measurableEmbedding
  have hm : MeasurePreserving (fun z : ℝ × ℝ => z+e) volume volume :=
    timeShift_preserving h
  have hv : (∫ z in strip L T, F z * φ z) =
      ∫ z in strip L (T-h), F (z+e) * φ (z+e) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
          mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (mt (@hp.2.2 z) hz))),
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun z h => mul_eq_zero_of_right _ (hz z h))]
    exact (hm.integral_comp he (fun z => F z * φ z)).symm
  have hj : IntegrableOn (fun z => F (z+e)) (strip L (T-h)) := by
    apply ((hm.integrableOn_comp_preimage he).mpr hi).mono_set
    intro z hz
    change (z.1+h ∈ Ioo 0 T ∧ z.2+0 ∈ Ioo 0 L)
    rw [add_zero]
    exact ⟨⟨add_pos hz.1.1 hh,lt_sub_iff_add_lt.mp hz.1.2⟩,hz.2⟩
  obtain ⟨B,hB⟩ := hp.2.1.exists_bound_of_continuous hp.1.continuous
  have hc : Continuous (fun z => φ (z+e)) := hp.1.continuous.comp (continuous_id.add continuous_const)
  have hb (z : ℝ × ℝ) : ‖φ (z+e)‖ ≤ B := hB _
  have h₁ : IntegrableOn (fun z => F z * φ (z+e)) (strip L T) :=
    hi.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall hb)
  have h₂ : IntegrableOn (fun z => F (z+e) * φ (z+e)) (strip L (T-h)) :=
    hj.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall hb)
  have h₃ : IntegrableOn (fun z => F z * φ z) (strip L T) :=
    hi.mul_bdd hp.1.continuous.aestronglyMeasurable (Eventually.of_forall hB)
  change 0 ≤ ∫ z in strip L T, F z * ((φ (z + e) - φ z) / h)
  simp_rw [← mul_div_assoc,mul_sub]
  rw [integral_div,integral_sub h₁ h₃,hu,hv,← integral_sub (h₁.mono_set hsub) h₂]
  apply div_nonneg _ hh.le
  have h₄ : IntegrableOn (fun z => F z * φ (z+e) - F (z+e) * φ (z+e)) (strip L (T-h)) :=
    (h₁.mono_set hsub).sub h₂
  rw [Measure.volume_eq_prod,strip] at h₄ ⊢
  rw [setIntegral_prod _ h₄]
  apply setIntegral_nonneg measurableSet_Ioo
  intro t ht
  apply integral_nonneg_of_ae
  filter_upwards [ha t ht] with x hx
  apply sub_nonneg.mpr
  apply mul_le_mul_of_nonneg_right _ (hn _)
  simpa only [e, Prod.mk_add_mk,add_zero] using hx

theorem ordered_weak {L T : ℝ} (hT : 0 < T) (F : ℝ → ℝ → ℝ)
    (hi : IntegrableOn (Function.uncurry F) (strip L T))
    (ha : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ∀ᵐ x ∂dx L, F t x ≤ F s x)
    (φ : Test) (hp : IsTest L T φ) (hn : ∀ z, 0 ≤ φ z) :
    0 ≤ ∫ z in strip L T, F z.1 z.2 * fderiv ℝ φ z (1,0) := by
  obtain ⟨b,hb,hmin⟩ := (IsCompact.insert (hp.2.1.image continuous_fst) T).exists_isLeast
    (insert_nonempty _ _)
  have h0 : 0 < b := by
    rcases hb with rfl | ⟨z,hz,rfl⟩
    · exact hT
    · exact (hp.2.2 hz).1.1
  have hd := hp.1.differentiable (by simp)
  obtain ⟨M,hM⟩ := (hp.2.1.fderiv ℝ).exists_bound_of_continuous
    (hp.1.continuous_fderiv (by simp))
  have hlim : Tendsto (fun h => ∫ z in strip L T,
      F z.1 z.2 * ((φ (z + (h,0)) - φ z)/h))
      (𝓝[>] 0) (𝓝 (∫ z in strip L T, F z.1 z.2 * fderiv ℝ φ z (1,0))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖F z.1 z.2‖ * M)
      _ _ (hi.norm.mul_const M)
    · filter_upwards with z
      have hd' : HasDerivAt (fun t => φ (t,z.2)) (fderiv ℝ φ z (1,0)) z.1 :=
        (hd z).hasFDerivAt.comp_hasDerivAt z.1
          ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))
      rcases z with ⟨t,x⟩
      simpa only [Prod.mk_add_mk,add_zero,smul_eq_mul,div_eq_inv_mul] using
        hd'.tendsto_slope_zero_right.const_mul (F t x)
    · filter_upwards with h
      exact hi.aestronglyMeasurable.mul (show Continuous
        (fun z => (φ (z+(h,0))-φ z)/h) from
          ((hp.1.continuous.comp (continuous_id.add continuous_const)).sub
            hp.1.continuous).div_const h).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : 0 < h := hh
      filter_upwards with z
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [norm_div,Real.norm_of_nonneg hh'.le,div_le_iff₀ hh']
      have hmv := (convex_univ : Convex ℝ (univ : Set (ℝ × ℝ))).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => hd z) (fun z _ => hM z) (mem_univ z) (mem_univ (z+(h,0)))
      have hm : ‖(z+(h,0))-z‖ = h := by
        rw [add_sub_cancel_left,Prod.norm_def]
        simp [Real.norm_of_nonneg hh'.le,hh'.le]
      rw [hm] at hmv
      exact hmv
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h0)] with h hh hh'
  have hh0 : 0 < h := hh
  apply ordered_forward hh0 hi _ hp hn
  · exact fun z hz => hh'.trans_le (hmin (mem_insert_of_mem _ (mem_image_of_mem _ hz)))
  · intro t ht
    have ht' := lt_sub_iff_add_lt.mp ht.2
    exact ha t ⟨ht.1.le,by linarith⟩ (t+h) ⟨(add_pos ht.1 hh0).le, ht'.le⟩
      (le_add_of_nonneg_right hh0.le)

end Glass
