import Paper.Sections.SpatialComparison
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! §8.4. Stability with an integrable time error across changes of partition. -/
open Set Real MeasureTheory Filter
open scoped NNReal
namespace Glass
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b t : ℝ} {u v : ℝ → E} {K : ℝ≥0}

private theorem trial_increment {r : ℝ → ℝ} {d : ℝ → E}
    (hab : a ≤ b) (hu : AbsolutelyContinuousOnInterval u a b)
    (hr : IntervalIntegrable r volume a b)
    (hd : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt u (d s) s ∧ ‖d s‖ ≤ r s) :
    ‖u b‖ ≤ ‖u a‖ + ∫ s in a..b, r s := by
  obtain ⟨p,hp,he⟩ := exists_dual_vector'' ℝ (u b)
  have hle (x : E) : p x ≤ ‖x‖ :=
    (le_abs_self _).trans ((p.le_opNorm x).trans
      ((mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans_eq (one_mul _)))
  have h := p.lipschitzWith.comp_absolutelyContinuousOnInterval hu
  have hi : (∫ s in a..b, deriv (p ∘ u) s) ≤ ∫ s in a..b, r s := by
    apply intervalIntegral.integral_mono_ae_restrict hab h.intervalIntegrable_deriv hr
    filter_upwards [hd] with s hs
    rw [(p.hasFDerivAt.comp_hasDerivAt s hs.1).deriv]
    exact (hle _).trans hs.2
  rw [h.integral_deriv_eq_sub,Function.comp_apply,Function.comp_apply,he] at hi
  change ‖u b‖ - p (u a) ≤ ∫ s in a..b, r s at hi
  linarith only [hi,hle (u a)]

theorem trial_gronwall {f g : ℝ → E → E}
    (ht : t ∈ Icc a b)
    (hu : AbsolutelyContinuousOnInterval u a b) (hv : AbsolutelyContinuousOnInterval v a b)
    (hf : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt u (f s (u s)) s)
    (hg : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt v (g s (v s)) s)
    (hl : ∀ᵐ s ∂volume.restrict (Icc a b), LipschitzWith K (f s))
    (hi : IntegrableOn (fun s => ‖f s (v s) - g s (v s)‖) (Icc a b)) :
    ‖u t - v t‖ ≤ (‖u a - v a‖ + ∫ s in Icc a b, ‖f s (v s) - g s (v s)‖) *
      exp ((b-a) * (K:ℝ)) := by
  have hab := ht.1.trans ht.2
  let r := fun s => ‖f s (v s) - g s (v s)‖
  let q := fun s => max a (min s b)
  have hq : Continuous q := continuous_const.max (continuous_id.min continuous_const)
  have hm (s) : q s ∈ Icc a b := ⟨le_max_left _ _,max_le hab (min_le_right _ _)⟩
  have he (s) (hs : s ∈ Icc a b) : q s = s := by
    simp [q,min_eq_left hs.2,max_eq_right hs.1]
  let D := fun s => ‖u (q s) - v (q s)‖
  have hD : Continuous D := by
    have hc := (hu.continuousOn.sub hv.continuousOn).norm
    rw [uIcc_of_le hab] at hc
    exact hc.comp_continuous hq hm
  have bound (x) (hx : x ∈ Icc a t) :
      D x ≤ (‖u a - v a‖ + ∫ s in Icc a b, r s) + ∫ s in a..x, D s * (K:ℝ) := by
    have hxb := hx.2.trans ht.2
    have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hxb
    have hsub' : uIcc a x ⊆ uIcc a b := by rwa [uIcc_of_le hx.1,uIcc_of_le hab]
    have hat := (hu.sub hv).mono hsub'
    have hir : IntervalIntegrable r volume a x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr (hi.mono_set hsub)
    have hid : IntervalIntegrable (fun s => D s * (K:ℝ)) volume a x := (hD.mul continuous_const).intervalIntegrable a x
    have hj := trial_increment (d := fun s => f s (u s) - g s (v s)) hx.1 hat (hir.add hid)
    have hk := hj (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hf,
        ae_restrict_of_ae_restrict_of_subset hsub hg,
        ae_restrict_of_ae_restrict_of_subset hsub hl,ae_restrict_mem measurableSet_Icc]
        with s hs hs' hL hsx
      refine ⟨hs.sub hs',?_⟩
      change ‖_ - _‖ ≤ r s + D s * (K:ℝ)
      have hh := hL.dist_le_mul (u s) (v s)
      rw [dist_eq_norm,dist_eq_norm] at hh
      unfold D
      rw [he s (hsub hsx),add_comm,mul_comm]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (f s (v s)) _).trans
        (add_le_add hh le_rfl))
    change ‖u x - v x‖ ≤ ‖u a - v a‖ + ∫ s in a..x, r s + D s * (K:ℝ) at hk
    rw [intervalIntegral.integral_add hir hid,intervalIntegral.integral_of_le hx.1,
      ← integral_Icc_eq_integral_Ioc,← add_assoc] at hk
    have hr : (∫ s in Icc a x, r s) ≤ ∫ s in Icc a b, r s :=
      setIntegral_mono_set hi (Eventually.of_forall fun s => norm_nonneg _) hsub.eventuallyLE
    unfold D
    rw [he x ⟨hx.1,hxb⟩]
    exact hk.trans (add_le_add (add_le_add le_rfl hr) le_rfl)
  have h := spatial_gronwall ht.1 hD continuous_const (fun _ _ => K.property) bound
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  have h₀ : 0 ≤ ∫ s in Icc a b, r s := integral_nonneg (fun _ => norm_nonneg _)
  have he' : D t = ‖u t - v t‖ := by unfold D; rw [he t ht]
  rw [he'] at h
  exact h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (sub_le_sub ht.2 le_rfl) K.property))
    (add_nonneg (norm_nonneg _) h₀))

end Glass
