import Paper.Sections.MeanDerivative

/-! Time traces for one-sided spatial averages. -/
open Set MeasureTheory Filter
open scoped Topology
namespace Glass

variable {L T h x : ℝ} {f g : Profile} {U : Path}

theorem rightMean_l1 (hh : 0 < h) (hx : x ∈ Ioo 0 (L-h))
    (hf : Integrable f (dx L)) (hg : Integrable g (dx L)) :
    ‖rightMean h f x - rightMean h g x‖ ≤ h⁻¹ * l1 L f g := by
  have hxh := le_add_of_nonneg_right (a := x) hh.le
  have hsub : Ioo x (x+h) ⊆ Ioo 0 L := Ioo_subset_Ioo hx.1.le (lt_sub_iff_add_lt.mp hx.2).le
  have hf' : IntegrableOn f (Ioo 0 L) := hf
  have hg' : IntegrableOn g (Ioo 0 L) := hg
  rw [rightMean_interval hh.le, rightMean_interval hh.le, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hh).le, intervalIntegral.integral_of_le hxh,
    intervalIntegral.integral_of_le hxh, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    ← integral_sub (hf'.mono_set hsub) (hg'.mono_set hsub)]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hh).le
  refine le_trans (norm_integral_le_integral_norm _) ?_
  exact setIntegral_mono_set (f := fun x => ‖f x - g x‖) (μ := volume) (t := Ioo 0 L)
    (hf.sub hg).norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ hy => hsub hy)

theorem rightMean_time_continuous (hh : 0 < h) (hx : x ∈ Ioo 0 (L-h))
    (hc : TimeContinuous L T U) :
    ContinuousOn (fun t => rightMean h (U t) x) (Icc 0 T) := by
  intro s hs
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun t => h⁻¹ * l1 L (U t) (U s)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact rightMean_l1 hh hx (hc t ht).1 (hc s hs).1
  · simpa only [mul_zero] using (hc s hs).2.const_mul h⁻¹

/-- A common exceptional set is obtained by using countably many times first,
then extending the identity by time continuity at almost every spatial point. -/
theorem ae_all_time_eq {F G : ℝ → ℝ → State}
    (hf : ∀ᵐ x ∂dx L, ContinuousOn (fun t => F t x) (Icc 0 T))
    (hg : ∀ᵐ x ∂dx L, ContinuousOn (fun t => G t x) (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, F t x = G t x) :
    ∀ᵐ x ∂dx L, ∀ t ∈ Icc 0 T, F t x = G t x := by
  obtain ⟨D,hD,hsub,hd⟩ := TopologicalSpace.exists_countable_dense_subset (Icc 0 T)
  have hdense : ∀ᵐ x ∂dx L, ∀ t ∈ D, F t x = G t x :=
    (ae_ball_iff hD).mpr fun t ht => he t (hsub ht)
  filter_upwards [hf,hg,hdense] with x hx hx' hx'' t ht
  exact Set.EqOn.of_subset_closure (fun {_} => hx'' _) hx hx' hsub hd ht

end Glass
