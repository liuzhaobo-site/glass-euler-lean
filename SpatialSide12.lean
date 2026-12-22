import SpatialOsc12

/-! Integrable rate control away from the exceptional windows. Transfer
a pointwise estimate on the representative to both endpoints and the
entire averaging interval without assuming pointwise equality of slices. -/
noncomputable section
open Set MeasureTheory Filter Metric
namespace Glass.JumpSign12
variable {γ L ρ h η : ℝ} {p : State} {f g : Profile} {ψ : ℝ → ℝ}

theorem mean_slice_oscillation (hh : 0 < h) (hf : Integrable f (dx L))
    {y : ℝ} (hy : y ∈ Ioo 0 (L-h)) (heq : SliceEq L f g)
    (hy' : f y = g y) (hs : ∀ z ∈ Icc 0 h, ‖g (y+z)-g y‖ ≤ 2*η) :
    ‖rightMean h f y - f y‖ ≤ 2*η := by
  have hm : MapsTo (fun z => y+z) (Ioo 0 h) (Ioo 0 L) := fun z hz =>
    ⟨add_pos hy.1 hz.1, (add_lt_add_right hz.2 y).trans (lt_sub_iff_add_lt.mp hy.2)⟩
  have he : ∀ᵐ z ∂dx h, f (y+z) = g (y+z) :=
    ((measurePreserving_add_left volume y).quasiMeasurePreserving.restrict hm).ae_eq_comp heq
  have : IsFiniteMeasure (dx h) := by unfold dx; infer_instance
  have ha : ∀ᵐ z ∂dx h, ‖f (y+z)-f y‖ ≤ 2*η := by
    filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with z hz hz'
    rw [hz,hy']
    exact hs z (Ioo_subset_Icc_self hz')
  have hi := integral_mono_ae ((rightMean_inner hy hf).sub (integrable_const (f y))).norm
    (integrable_const (2*η)) ha
  refine (rightMean_sub_bound hh hf hy (f y)).trans ?_
  refine (mul_le_mul_of_nonneg_left hi (inv_pos.mpr hh).le).trans_eq ?_
  rw [integral_const,smul_eq_mul,measureReal_def,dx,Measure.restrict_apply_univ,
    Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hh.le,inv_mul_cancel_left₀ hh.ne']

def spatialRate (γ : ℝ) (ψ : ℝ → ℝ) (f : Profile) (h y : ℝ) : ℝ :=
  ψ y * fderiv ℝ (entropy γ) (rightMean h f y)
    (h⁻¹ • (flux γ (f y) - flux γ (f (y+h))))

theorem rate_away (hg : 1 < γ) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Near L p ρ f)
    (hd : Continuous ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ η h : ℝ, 0 < η → 0 < h → h < L →
      ∀ (g : Profile), SliceEq L f g → ∀ W : Set ℝ,
      (∀ y ∈ tsupport ψ, y ∉ W → ∀ z ∈ Icc 0 h, ‖g (y+z)-g y‖ ≤ 2*η) →
      ∀ᵐ y ∂dx (L-h), y ∉ W →
        ‖spatialRate γ ψ f h y‖ ≤ C * η * h⁻¹ * ‖f (y+h) - f y‖ := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := L)).exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨C,hC,hc⟩ := flux_local_oscillation hg hk
  refine ⟨(|B|+1)*C,by positivity,?_⟩
  intro η h he hh hl g heq W hs
  have hv : ∀ᵐ x ∂dx L, f x ∈ closedBall p ρ := by
    simpa only [mem_closedBall,dist_eq_norm] using near_ae hr.le hb
  have hm : MapsTo (fun x => x+h) (Ioo 0 (L-h)) (Ioo 0 L) :=
    fun _ hx => ⟨add_pos hx.1 hh, lt_sub_iff_add_lt.mp hx.2⟩
  have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.restrict hm
  have hsub : Ioo 0 (L-h) ⊆ Ioo 0 L := Ioo_subset_Ioo le_rfl (sub_le_self L hh.le)
  have hv' : ∀ᵐ x ∂dx (L-h), f (x+h) ∈ closedBall p ρ := hshift.ae hv
  have heq' : ∀ᵐ x ∂dx (L-h), f (x+h) = g (x+h) := hshift.ae_eq_comp heq
  filter_upwards [ae_restrict_mem measurableSet_Ioo,heq',hv',
    ae_restrict_of_ae_restrict_of_subset hsub hv,
    ae_restrict_of_ae_restrict_of_subset hsub heq] with y hy heq' hv' hy' heqy
  intro hn
  unfold spatialRate
  by_cases hyw : y ∈ tsupport ψ
  · have hz := hs y hyw hn
    have hm' := mean_slice_oscillation hh hb.1 hy heq heqy hz
    have hstep : ‖f (y+h)-f y‖ ≤ 2*η := by
      rw [heq',heqy]
      exact hz h (right_mem_Icc.mpr hh.le)
    have hm'' := mean_range hh hl hb.1 hv (show y ∈ uIcc 0 (L-h) from by
      rw [uIcc_of_le (sub_nonneg.mpr hl.le)]
      exact Ioo_subset_Icc_self hy)
    have hw := hc η he _ hy' _ hv' _ hm'' hm' hstep
    rw [map_smul,norm_mul,norm_smul,Real.norm_eq_abs (h⁻¹),abs_of_pos (inv_pos.mpr hh)]
    refine (mul_le_mul ((hB y (Ioo_subset_Icc_self (hsub hy))).trans
      (show B ≤ |B|+1 by linarith [le_abs_self B]))
      (mul_le_mul_of_nonneg_left hw (inv_pos.mpr hh).le)
      (by positivity) (by positivity)).trans_eq ?_
    ring
  · rw [image_eq_zero_of_notMem_tsupport hyw,zero_mul,norm_zero]
    positivity

end Glass.JumpSign12
