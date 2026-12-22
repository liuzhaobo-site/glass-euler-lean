import MeanWeighted12
import PressureShift12

/-! A spacetime majorant suffices, with no continuity requirement on the
spatial commutator in the time variable. -/
noncomputable section
open Set Real MeasureTheory Filter Metric
open scoped ContDiff
namespace Glass.EntropyLocal12

variable {γ L T h ρ r M : ℝ} {U : Path} {p : State} {f : Profile}

def Envelope (γ L T h : ℝ) (U : Path) (J : ℝ) : Prop :=
  ∃ F : ℝ × ℝ → ℝ, Integrable F (slab (L-h) T) ∧
    (∫ t, ∫ x, F (t,x) ∂dx (L-h) ∂dx T) ≤ J ∧
    ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 (L-h), ‖fluxResidual γ h (U t) x‖ ≤ F (t,x)

theorem slope_bound (hh : 0 < h) (hl : h < L)
    (hρ : 0 < ρ) (hf : Near L p ρ f) :
    ∀ᵐ x ∂dx (L-h), ‖deriv (rightMean h f) x‖ ≤ h⁻¹*(2*ρ) := by
  have hv := near_ae hρ.le hf
  have hm : MapsTo (fun x => x+h) (Ioo 0 (L-h)) (Ioo 0 L) :=
    fun _ hx => ⟨add_pos hx.1 hh,lt_sub_iff_add_lt.mp hx.2⟩
  have hv₁ := hv.filter_mono (ae_mono (Measure.restrict_mono
    (Ioo_subset_Ioo le_rfl (sub_le_self L hh.le)) le_rfl))
  have hv₂ := ((measurePreserving_add_right volume h).quasiMeasurePreserving.restrict hm).ae hv
  filter_upwards [hv₁,hv₂,rightMean_hasDerivAt hh.le hl.le hf.1] with x hx hy he
  rw [he.deriv,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hh).le
  exact (norm_sub_le_norm_sub_add_norm_sub _ p _).trans
    (by rw [norm_sub_rev p]; linarith only [hx,hy])

theorem weighted_envelope (hg : 1 < γ) (hp : Physical γ p) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧
    ∀ L T ρ h J : ℝ, 0 < T → 0 < ρ → ρ ≤ r → 0 < h → h < L →
    ∀ U, Admissible γ L T U → Budget L T p ρ U → Envelope γ L T h U J →
    ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → tsupport ψ ⊆ Ioo 0 (L-h) →
    (∀ x, ψ x ∈ Icc (0:ℝ) 1) → ∀ A : ℝ, 0 ≤ A → (∀ x, ‖deriv ψ x‖ ≤ A) →
      (∫ x, ψ x * (entropy γ (rightMean h (U T) x) -
        entropy γ (rightMean h (U 0) x)) ∂dx (L-h)) ≤ (A*M + M*(h⁻¹*(2*ρ)))*J := by
  obtain ⟨r,hr,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds hp)
  obtain ⟨M,hM,ds⟩ := meanDS_bounds hg hK
  refine ⟨r,M,hr,hM,?_⟩
  intro L T ρ h J hT hρ hρr hh hl U hu hb hF ψ hψ hs hw A hA hd
  obtain ⟨F,hFi,hFJ,hFb⟩ := hF
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᵐ x ∂dx L, U t x ∈ closedBall p r := by
    filter_upwards [near_ae hρ.le (hb.2 t ht)] with x hx
    rw [mem_closedBall,dist_eq_norm]
    exact hx.trans hρr
  have hv' (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Ioo 0 (L-h)) :
      rightMean h (U t) x ∈ closedBall p r := by
    apply mean_range hh hl (hb.2 t ht).1 (hv t ht)
    rw [uIcc_of_le (sub_nonneg.mpr hl.le)]
    exact Ioo_subset_Icc_self hx
  obtain ⟨he,hi⟩ := mean_entropy_time hg hT hh hl hu hb.1 (isCompact_closedBall p r)
    hK hv' hψ.continuous (mean_evolution hg (hh.trans hl) hT hh hu hb.1)
  rw [he]
  have : IsFiniteMeasure (dx T) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx (L-h)) := by unfold dx; infer_instance
  have hc : 0 ≤ A*M + M*(h⁻¹*(2*ρ)) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hFJ hc)
  rw [← integral_const_mul]
  refine integral_mono_ae hi (hFi.integral_prod_left.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hFi.prod_right_ae] with t ht htF
  have ht' := Ioo_subset_Icc_self ht
  have hn := hb.2 t ht'
  obtain ⟨ha,hr'⟩ := mean_ac_pair hg hh hl hK hn.1 (hv t ht')
  have hj : Integrable (fluxResidual γ h (U t)) (dx (L-h)) := by
    have hc' := hr'.continuousOn
    rw [uIcc_of_le (sub_nonneg.mpr hl.le)] at hc'
    exact hc'.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have est := New12.weighted_residual (sub_nonneg.mpr hl.le) hM.le hA
    (show 0 ≤ h⁻¹*(2*ρ) by positivity) ha hr' hψ hs hw hd (by
      filter_upwards [ds L h hh hl _ hn.1 (hv t ht'),slope_bound hh hl hρ hn] with x hx hy
      exact ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_left hy hM.le)⟩) hj
  refine le_trans (le_of_eq ?_) (est.trans (mul_le_mul_of_nonneg_left
    (integral_mono_ae hj.norm htF ?_) hc))
  · rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [mean_cancellation hg hh hl hK t hn.1 (hv t ht')] with x hx
    exact (congrArg (ψ x * ·) hx).trans (mul_neg _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hFb t ht x hx

end Glass.EntropyLocal12
