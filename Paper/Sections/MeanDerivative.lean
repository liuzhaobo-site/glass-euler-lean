import Paper.Sections.MeanTranslation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-! Spatial derivatives and total spatial mass of the derivative of the right mean. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Glass

section Primitives
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F g : ℝ → E} {a b : ℝ}

/-- Transfer absolute continuity from the scalar integral of the norm. -/
theorem ac_of_integral_sub_eq (hab : a ≤ b) (hi : IntervalIntegrable g volume a b)
    (he : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, F y - F x = ∫ t in x..y, g t) :
    AbsolutelyContinuousOnInterval F a b := by
  have hp := hi.norm.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  rw [absolutelyContinuousOnInterval_iff] at hp ⊢
  intro ε hε
  obtain ⟨δ,hd,hp⟩ := hp ε hε
  refine ⟨δ,hd,fun P hP hlen => lt_of_le_of_lt ?_ (hp P hP hlen)⟩
  apply Finset.sum_le_sum
  intro i hi'
  obtain ⟨hx,hy⟩ := hP.1 i hi'
  have hx' := hi.norm.mono_set (uIcc_subset_uIcc_left hx)
  have hy' := hi.norm.mono_set (uIcc_subset_uIcc_left hy)
  rw [uIcc_of_le hab] at hx hy
  rw [dist_eq_norm_sub, he _ hy _ hx, Real.dist_eq,
    intervalIntegral.integral_interval_sub_left hx' hy']
  exact intervalIntegral.norm_integral_le_abs_integral_norm

theorem ae_deriv_of_integral_sub_eq [CompleteSpace E] (hab : a ≤ b)
    (hi : IntervalIntegrable g volume a b)
    (he : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, F y - F x = ∫ t in x..y, g t) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), HasDerivAt F (g x) x := by
  filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
    ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo a b))]
    with x hx hax
  rw [uIcc_of_le hab] at hx
  refine ((hx (Ioo_subset_Icc_self hax) a (left_mem_Icc.mpr hab)).add_const
    (F a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hax.1 hax.2] with y hy
  exact sub_eq_iff_eq_add.mp (he a (left_mem_Icc.mpr hab) y (Ioo_subset_Icc_self hy))

end Primitives

variable {L h ρ : ℝ} {f : Profile}

theorem rightMean_interval (hh : 0 ≤ h) (f : Profile) (x : ℝ) :
    rightMean h f x = h⁻¹ • ∫ y in x..(x+h), f y := by
  rw [rightMean, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh,
    intervalIntegral.integral_comp_add_left, add_zero]

theorem rightMean_sub_eq (hh : 0 ≤ h) (hf : Integrable f (dx L))
    (x : ℝ) (hx : x ∈ Icc 0 (L-h)) (y : ℝ) (hy : y ∈ Icc 0 (L-h)) :
    rightMean h f y - rightMean h f x =
      ∫ z in x..y, h⁻¹ • (f (z+h) - f z) := by
  have hl : 0 ≤ L := by linarith [hx.1,hx.2]
  have hi : IntervalIntegrable f volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hl).mpr hf
  have hsub : Icc 0 (L-h) ⊆ Icc 0 L := Icc_subset_Icc le_rfl (sub_le_self L hh)
  have hm : MapsTo (fun t => t+h) (Icc 0 (L-h)) (Icc 0 L) :=
    fun _ ht => ⟨add_nonneg ht.1 hh, le_sub_iff_add_le.mp ht.2⟩
  have hint {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) :
      IntervalIntegrable f volume s t :=
    hi.mono_set ((uIcc_subset_Icc hs ht).trans (uIcc_of_le hl).symm.subset)
  have hs : IntervalIntegrable (fun t => f (t+h)) volume x y := by
    simpa using (hint (hm hx) (hm hy)).comp_add_right h
  rw [rightMean_interval hh, rightMean_interval hh, ← smul_sub,
    intervalIntegral.integral_smul, intervalIntegral.integral_sub hs (hint (hsub hx) (hsub hy)),
    intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_interval_sub_interval_comm' (hint (hsub hy) (hm hy))
      (hint (hsub hx) (hm hx)) (hint (hsub hy) (hsub hx))]

theorem rightMean_slope_integrable (hh : 0 ≤ h) (hf : Integrable f (dx L)) :
    Integrable (fun x => h⁻¹ • (f (x+h) - f x)) (dx (L-h)) := by
  have hi : IntegrableOn f (Ioo 0 L) := hf
  exact ((shifted_slice_integrable hh hf).sub
    (hi.mono_set (Ioo_subset_Ioo le_rfl (sub_le_self L hh)))).smul h⁻¹

theorem rightMean_ac (hh : 0 ≤ h) (hl : h ≤ L) (hf : Integrable f (dx L)) :
    AbsolutelyContinuousOnInterval (rightMean h f) 0 (L-h) :=
  ac_of_integral_sub_eq (sub_nonneg.mpr hl)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_nonneg.mpr hl)).mpr
      (rightMean_slope_integrable hh hf)) (rightMean_sub_eq hh hf)

theorem rightMean_hasDerivAt (hh : 0 ≤ h) (hl : h ≤ L) (hf : Integrable f (dx L)) :
    ∀ᵐ x ∂dx (L-h), HasDerivAt (rightMean h f) (h⁻¹ • (f (x+h) - f x)) x :=
  ae_deriv_of_integral_sub_eq (sub_nonneg.mpr hl)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_nonneg.mpr hl)).mpr
      (rightMean_slope_integrable hh hf)) (rightMean_sub_eq hh hf)

theorem rightMean_deriv_integrable (hh : 0 ≤ h) (hl : h ≤ L) (hf : Integrable f (dx L)) :
    Integrable (deriv (rightMean h f)) (dx (L-h)) :=
  (rightMean_slope_integrable hh hf).congr
    ((rightMean_hasDerivAt hh hl hf).mono fun _ hx => hx.deriv.symm)

theorem rightMean_deriv_bound (hh : 0 < h) (hl : h < L) (hr : 0 < ρ)
    (ht : tv L f ≤ ENNReal.ofReal ρ) :
    (∫ x in Ioo 0 (L-h), ‖deriv (rightMean h f) x‖) ≤ ρ := by
  have he : (fun x => ‖deriv (rightMean h f) x‖) =ᵐ[dx (L-h)]
      (fun x => h⁻¹ * ‖f (x+h) - f x‖) := by
    filter_upwards [rightMean_hasDerivAt hh.le hl.le (tv_slice_integrable ht)] with x hx
    rw [hx.deriv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
  unfold dx at he
  rw [integral_congr_ae he, integral_const_mul, inv_mul_le_iff₀ hh]
  exact tv_translation hh hl hr ht

end Glass
