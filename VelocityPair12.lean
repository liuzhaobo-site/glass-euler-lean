import Paper.Sections.MeanLaw
import Paper.Sections.MeanStrip

/-! A time integration by parts using only the first two conservation
laws. The two spatial windows have independent lengths. -/
noncomputable section
open Set Real MeasureTheory Filter
namespace Glass.EntropyLocal12

variable {γ L T h k : ℝ} {U : Path}

def V (h : ℝ) (U : Path) (t x : ℝ) := U t (x+h) 1 - U t x 1
def A (p : State) (h : ℝ) (U : Path) (t x : ℝ) :=
  h * (rightMean h (U t) x 0 - p 0)
def W (h k : ℝ) (U : Path) (t x : ℝ) :=
  rightMean k (U t) (x+h) 1 - rightMean k (U t) x 1
def P (γ k : ℝ) (U : Path) (t x : ℝ) :=
  k⁻¹ * (pressure γ (U t x)-pressure γ (U t (x+k)))

theorem mean_primitives (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hh : 0 < h)
    (hu : Admissible γ L T U) (hc : TimeContinuous L T U) (p : State) :
    ∀ᵐ x ∂dx (L-h),
      (AbsolutelyContinuousOnInterval (fun t => A p h U t x) 0 T ∧
        ∀ᵐ t ∂dx T, HasDerivAt (fun z => A p h U z x) (V h U t x) t) ∧
      (AbsolutelyContinuousOnInterval (fun t => rightMean h (U t) x 1) 0 T ∧
        ∀ᵐ t ∂dx T, HasDerivAt (fun z => rightMean h (U z) x 1) (P γ h U t x) t) := by
  let c (i : Fin 3) := (EuclideanSpace.proj i : State →L[ℝ] ℝ)
  filter_upwards [mean_evolution hg hL hT hh hu hc] with x hx
  have ha := (c 0).lipschitzWith.comp_absolutelyContinuousOnInterval hx.1
  have hb := (c 1).lipschitzWith.comp_absolutelyContinuousOnInterval hx.1
  have hp : AbsolutelyContinuousOnInterval (fun _ => p 0) 0 T :=
    (show ContDiff ℝ 1 (fun _ : ℝ => p 0) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval
  refine ⟨⟨((ha.sub hp).const_mul h),?_⟩,⟨hb,?_⟩⟩
  · filter_upwards [hx.2] with t ht
    have h₀ := ((((c 0).hasFDerivAt.comp_hasDerivAt t ht).sub_const (p 0)).const_mul h)
    have he : h * (c 0) (meanSlope γ h U t x) = V h U t x := by
      change h * (h⁻¹ * (-U t x 1-(-U t (x+h) 1))) = _
      rw [mul_inv_cancel_left₀ hh.ne',V]
      ring
    rw [he] at h₀
    exact h₀
  filter_upwards [hx.2] with t ht
  exact (c 1).hasFDerivAt.comp_hasDerivAt t ht

theorem time_product {F G f g : ℝ → ℝ} (hT : 0 ≤ T)
    (hF : AbsolutelyContinuousOnInterval F 0 T) (hG : AbsolutelyContinuousOnInterval G 0 T)
    (hf : ∀ᵐ t ∂dx T, HasDerivAt F (f t) t)
    (hg : ∀ᵐ t ∂dx T, HasDerivAt G (g t) t) :
    Integrable (fun t => f t * G t) (dx T) ∧
    Integrable (fun t => F t * g t) (dx T) ∧
    (∫ t, f t * G t ∂dx T) = F T*G T-F 0*G 0-(∫ t, F t*g t ∂dx T) := by
  have h₁ : (fun t => deriv F t*G t) =ᵐ[dx T] (fun t => f t*G t) :=
    hf.mono fun t ht => by simp only [ht.deriv]
  have h₂ : (fun t => F t*deriv G t) =ᵐ[dx T] (fun t => F t*g t) :=
    hg.mono fun t ht => by simp only [ht.deriv]
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
    (hF.intervalIntegrable_deriv.mul_continuousOn hG.continuousOn)
  have hj := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
    (hG.intervalIntegrable_deriv.continuousOn_mul hF.continuousOn)
  refine ⟨hi.congr h₁,hj.congr h₂,?_⟩
  rw [← integral_congr_ae h₁,← integral_congr_ae h₂]
  have h := hF.integral_mul_deriv_eq_deriv_mul hG
  rw [intervalIntegral.integral_of_le hT,intervalIntegral.integral_of_le hT,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at h
  unfold dx
  linarith only [h]

theorem velocity_identity (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T)
    (hh : 0 < h) (hk : 0 < k)
    (hu : Admissible γ L T U) (hc : TimeContinuous L T U) (p : State) :
    ∀ᵐ x ∂dx (L-h-k),
      Integrable (fun t => V h U t x * W h k U t x) (dx T) ∧
      Integrable (fun t => A p h U t x * (P γ k U t (x+h) - P γ k U t x)) (dx T) ∧
      (∫ t, V h U t x * W h k U t x ∂dx T) =
        A p h U T x * W h k U T x - A p h U 0 x * W h k U 0 x -
          ∫ t, A p h U t x * (P γ k U t (x+h) - P γ k U t x) ∂dx T := by
  have ha := mean_primitives hg hL hT hh hu hc p
  have hb := mean_primitives hg hL hT hk hu hc p
  have hm : MapsTo (fun x => x+h) (Ioo 0 (L-h-k)) (Ioo 0 (L-k)) :=
    fun _ hx => ⟨add_pos hx.1 hh,by linarith [hx.2]⟩
  have hf₁ := ha.filter_mono (ae_mono (Measure.restrict_mono
    (Ioo_subset_Ioo le_rfl (sub_le_self (L-h) hk.le)) le_rfl))
  have hf₂ := hb.filter_mono (ae_mono (Measure.restrict_mono
    (Ioo_subset_Ioo (le_refl 0) (show L-h-k ≤ L-k by linarith)) le_rfl))
  have hf₃ := ((measurePreserving_add_right volume h).quasiMeasurePreserving.restrict hm).ae hb
  filter_upwards [hf₁,hf₂,hf₃] with x hx hy hz
  exact time_product hT.le hx.1.1 (hz.2.1.sub hy.2.1) hx.1.2
    ((hz.2.2.and hy.2.2).mono fun _ ht => ht.1.sub ht.2)

end Glass.EntropyLocal12

