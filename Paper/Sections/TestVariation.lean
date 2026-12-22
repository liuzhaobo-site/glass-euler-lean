import Paper.Sections.Exhaust
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-! Distributional variation from one-sided translation estimates.
The scalar test is compactly supported in the open interval. -/
open Set MeasureTheory Filter Function
open scoped Topology ContDiff
namespace Glass
variable {L h : ℝ} {f ψ : ℝ → ℝ}

private theorem scalar_shifted (hh : 0 < h) (hf : IntegrableOn f (Ioo 0 L)) :
    IntegrableOn (fun x => f (x+h)) (Ioo 0 (L-h)) := by
  have he : MeasurableEmbedding (fun x : ℝ => x+h) :=
    (Homeomorph.addRight h).isClosedEmbedding.measurableEmbedding
  apply ((measurePreserving_add_right volume h).integrableOn_comp_preimage he |>.mpr hf).mono_set
  exact fun x hx => ⟨add_pos hx.1 hh,lt_sub_iff_add_lt.mp hx.2⟩

private theorem pair_shift (hh : 0 < h) (hf : Integrable f (dx L))
    (hc : Continuous ψ) (hs : tsupport ψ ⊆ Ioo h L) (hb : ∀ x, |ψ x| ≤ 1) :
    (∫ x in Ioo 0 L, f x * ((ψ (x+h) - ψ x)/h)) =
      (∫ x in Ioo 0 (L-h), (f x - f (x+h)) * ψ (x+h)) / h := by
  have hz (x : ℝ) (hx : x ∉ Ioo 0 (L-h)) : ψ (x+h) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h'
    exact hx ⟨by linarith [(hs h').1],lt_sub_iff_add_lt.mpr (hs h').2⟩
  have hs' : Ioo (0:ℝ) (L-h) ⊆ Ioo 0 L := Ioo_subset_Ioo le_rfl (sub_le_self _ hh.le)
  have hu : (∫ x in Ioo 0 L, f x * ψ (x+h)) = ∫ x in Ioo 0 (L-h), f x * ψ (x+h) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => mul_eq_zero_of_right _ (hz x (mt (@hs' x) hx))),
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => mul_eq_zero_of_right _ (hz x hx))]
  have hv : (∫ x in Ioo 0 L, f x * ψ x) = ∫ x in Ioo 0 (L-h), f (x+h) * ψ (x+h) := by
    have h₀ := hs.trans (Ioo_subset_Ioo hh.le le_rfl)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (mt (@h₀ x) hx))),
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => mul_eq_zero_of_right _ (hz x hx))]
    exact (integral_add_right_eq_self (fun x => f x * ψ x) h).symm
  have hi : IntegrableOn f (Ioo 0 L) := hf
  have hj := scalar_shifted hh hi
  have ha : Continuous (fun x => ψ (x+h)) := hc.comp (continuous_id.add continuous_const)
  have he (x : ℝ) : ‖ψ (x+h)‖ ≤ 1 := hb _
  simp_rw [← mul_div_assoc, mul_sub, sub_mul]
  rw [integral_div, integral_sub
    (hi.mul_bdd ha.aestronglyMeasurable (Eventually.of_forall he))
    (hi.mul_bdd hc.aestronglyMeasurable (c := 1) (Eventually.of_forall hb)),
    hu,hv,integral_sub
    ((hi.mono_set hs').mul_bdd ha.aestronglyMeasurable (Eventually.of_forall he))
    (hj.mul_bdd ha.aestronglyMeasurable (Eventually.of_forall he))]

theorem test_variation {L D : ℝ} {f ψ : ℝ → ℝ} (hL : 0 < L)
    (hf : Integrable f (dx L)) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ioo 0 L) (hb : ∀ x, |ψ x| ≤ 1)
    (hd : ∀ h : ℝ, 0 < h → h < L → (∫ x in Ioo 0 (L-h), |f (x+h) - f x|) ≤ D*h) :
    |∫ x in Ioo 0 L, f x * deriv ψ x| ≤ D := by
  obtain ⟨b,hb',hmin⟩ := (IsCompact.insert hc L).exists_isLeast (insert_nonempty _ _)
  have h0 : 0 < b := by
    rcases hb' with rfl | h
    · exact hL
    · exact (hs h).1
  have hdψ := hψ.differentiable (by decide)
  obtain ⟨M,hM⟩ := hc.deriv.exists_bound_of_continuous (hψ.continuous_deriv (by simp))
  have hlim : Tendsto (fun h => ∫ x in Ioo 0 L, f x * ((ψ (x+h) - ψ x)/h))
      (𝓝[>] 0) (𝓝 (∫ x in Ioo 0 L, f x * deriv ψ x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ * M)
      _ _ (hf.norm.mul_const M)
    · filter_upwards with x
      simpa only [smul_eq_mul,div_eq_inv_mul] using
        ((hdψ x).hasDerivAt.tendsto_slope_zero_right.const_mul (f x))
    · filter_upwards with h
      exact hf.aestronglyMeasurable.mul (show Continuous
        (fun x => (ψ (x+h)-ψ x)/h) by have := hψ.continuous; fun_prop).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : 0 < h := hh
      filter_upwards with x
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [norm_div,Real.norm_of_nonneg hh'.le,div_le_iff₀ hh']
      simpa only [add_sub_cancel_left,Real.norm_of_nonneg hh'.le] using
        (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
          (fun x _ => hdψ x) (fun x _ => hM x) (mem_univ x) (mem_univ (x+h))
  apply le_of_tendsto hlim.abs
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h0)] with h hh hh'
  have hh0 : 0 < h := hh
  have hhl : h < L := hh'.trans_le (hmin (mem_insert _ _))
  have hs' : tsupport ψ ⊆ Ioo h L :=
    fun x hx => ⟨hh'.trans_le (hmin (mem_insert_of_mem _ hx)),(hs hx).2⟩
  rw [pair_shift hh0 hf hψ.continuous hs' hb, abs_div,abs_of_pos hh0,div_le_iff₀ hh0,
    ← Real.norm_eq_abs]
  apply le_trans _ (hd h hh0 hhl)
  have hi : IntegrableOn f (Ioo 0 L) := hf
  have hj := scalar_shifted hh0 hi
  apply norm_integral_le_of_norm_le
  · exact (hj.sub (hi.mono_set (Ioo_subset_Ioo le_rfl (sub_le_self _ hh0.le)))).abs
  · filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb _)

end Glass
