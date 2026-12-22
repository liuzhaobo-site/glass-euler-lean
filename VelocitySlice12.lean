import VelocityPair12
import Paper.Sections.BVCoord

/-! Fixed-time controls on the velocity increment and its error when
a second right mean is used in the time integration by parts. -/
noncomputable section
open Set Real MeasureTheory Filter Metric
namespace Glass.EntropyLocal12

variable {γ L T R h k ρ t : ℝ} {U : Path} {p : State}

theorem shift_l1 {F : ℝ → ℝ} (hF : Integrable F (dx L)) (hR : 0 ≤ R)
    (hh : 0 ≤ h) (hr : R+h ≤ L) :
    Integrable (fun x => F (x+h)) (dx R) ∧
      (∫ x, |F (x+h)| ∂dx R) ≤ ∫ x, |F x| ∂dx L := by
  have hs : MapsTo (fun x => x+h) (Ioo 0 R) (Ioo 0 L) :=
    fun x hx => ⟨add_pos_of_pos_of_nonneg hx.1 hh,(add_lt_add_left hx.2 _).trans_le hr⟩
  have hm := (measurePreserving_add_right volume h).restrict_preimage
    (measurableSet_Ioo : MeasurableSet (Ioo 0 L))
  refine ⟨IntegrableOn.mono_set (hm.integrable_comp_of_integrable hF) hs.subset_preimage,?_⟩
  unfold dx
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_comp_add_right (fun x => |F x|),zero_add,
    intervalIntegral.integral_of_le (by linarith : h ≤ R+h),integral_Ioc_eq_integral_Ioo]
  exact setIntegral_mono_set hF.abs (Eventually.of_forall fun _ => abs_nonneg _)
    (Ioo_subset_Ioo hh hr).eventuallyLE

theorem diff_l1 {F : ℝ → ℝ} (hF : Integrable F (dx L)) (hR : 0 ≤ R)
    (hh : 0 ≤ h) (hr : R+h ≤ L) :
    Integrable (fun x => F (x+h)-F x) (dx R) ∧
      (∫ x, |F (x+h)-F x| ∂dx R) ≤ 2*∫ x, |F x| ∂dx L := by
  obtain ⟨hi,hb⟩ := shift_l1 hF hR hh hr
  have h₀ := shift_l1 hF hR (le_refl 0) (by linarith)
  simp only [add_zero] at h₀
  refine ⟨hi.sub h₀.1,?_⟩
  refine (integral_mono (hi.sub h₀.1).abs (hi.abs.add h₀.1.abs)
    (fun x => abs_sub _ _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi.abs h₀.1.abs]
  linarith only [hb,h₀.2]

theorem velocity_slice (hh : 0 < h) (hk : 0 < k) (hl : h+k < L)
    (hr : 0 < ρ) (ht : Near L p ρ (U t)) :
    (Integrable (V h U t) (dx (L-h-k)) ∧
      (∫ x, |V h U t x| ∂dx (L-h-k)) ≤ h*ρ) ∧
    (Integrable (fun x => W h k U t x - V h U t x) (dx (L-h-k)) ∧
      (∫ x, |W h k U t x - V h U t x| ∂dx (L-h-k)) ≤ k*ρ) ∧
    (Integrable (W h k U t) (dx (L-h-k)) ∧
      (∫ x, |W h k U t x| ∂dx (L-h-k)) ≤ (h+k)*ρ) := by
  have htv : tv L (U t) ≤ ENNReal.ofReal ρ := (le_add_left le_rfl).trans ht.2
  have hR : 0 ≤ L-h-k := by linarith
  let c : State →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hv : Integrable (V h U t) (dx (L-h)) :=
    c.integrable_comp (tv_difference_integrable hh.le htv)
  have h₀ := shift_l1 hv hR (le_refl 0) (by linarith)
  simp only [add_zero] at h₀
  have h₁ := h₀.2.trans ((integral_mono hv.abs (tv_difference_integrable hh.le htv).norm
    (fun x => PiLp.norm_apply_le (U t (x+h) - U t x) 1)).trans
    (tv_translation hh (by linarith) hr htv))
  let F := fun x => rightMean k (U t) x 1 - U t x 1
  have hu : Integrable (U t) (dx (L-k)) :=
    IntegrableOn.mono_set ht.1 (Ioo_subset_Ioo le_rfl (sub_le_self _ hk.le))
  have hD := (rightMean_integrable k ht.1).sub hu
  have hF : Integrable F (dx (L-k)) := c.integrable_comp hD
  have h₂ : (∫ x, |F x| ∂dx (L-k)) ≤ k*ρ/2 :=
    (integral_mono hF.abs hD.norm (fun x =>
      PiLp.norm_apply_le (rightMean k (U t) x - U t x) 1)).trans
      (rightMean_translation hk (by linarith) hr htv)
  obtain ⟨h₃,h₄⟩ := diff_l1 hF hR hh.le (by linarith)
  have he : (fun x => F (x+h)-F x) = (fun x => W h k U t x - V h U t x) := by
    funext x
    unfold F W V
    ring
  rw [he] at h₃
  rw [show (∫ x, |F (x+h)-F x| ∂dx (L-h-k)) =
      (∫ x, |W h k U t x-V h U t x| ∂dx (L-h-k)) by
    exact integral_congr_ae (Eventually.of_forall (fun x => congrArg abs (congrFun he x)))] at h₄
  have h₅ : (∫ x, |W h k U t x-V h U t x| ∂dx (L-h-k)) ≤ k*ρ := by linarith only [h₂,h₄]
  have hw : Integrable (W h k U t) (dx (L-h-k)) := by
    change Integrable (W h k U t - V h U t) _ at h₃
    simpa only [sub_add_cancel] using (h₃.add h₀.1)
  refine ⟨⟨h₀.1,h₁⟩,⟨h₃,h₅⟩,hw,?_⟩
  refine (integral_mono hw.abs (h₃.abs.add h₀.1.abs)
    (fun x => by simpa using abs_sub_le (W h k U t x) (V h U t x) 0)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h₃.abs h₀.1.abs]
  linarith only [h₁,h₅]

end Glass.EntropyLocal12

