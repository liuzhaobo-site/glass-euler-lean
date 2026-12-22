import VelocityStrip12
noncomputable section
open Set Real MeasureTheory Filter Metric
namespace Glass.EntropyLocal12

variable {γ L T h k ρ r M J : ℝ} {U : Path} {p : State}

def D (γ h k : ℝ) (U : Path) (t x : ℝ) := P γ k U t (x+h)-P γ k U t x

theorem time_VW (hg : 1 < γ) (hT : 0 < T)
    (hh : 0 < h) (hk : 0 < k) (hl : h+k < L)
    (hu : Admissible γ L T U) (hb : Budget L T p ρ U) (hr : 0 < ρ) :
    ∀ᵐ x ∂dx (L-h-k), Integrable (fun t => D γ h k U t x) (dx T) →
      (∫ t, V h U t x * W h k U t x ∂dx T) ≤
        h*ρ*(|W h k U T x| + |W h k U 0 x|) + h*ρ*∫ t, |D γ h k U t x| ∂dx T := by
  have hL : 0 < L := by linarith
  have hhl : h < L := by linarith
  filter_upwards [velocity_identity hg hL hT hh hk hu hb.1 p,ae_restrict_mem measurableSet_Ioo]
    with x hx hx'
  intro hi
  have hA (t : ℝ) (ht : t ∈ Icc 0 T) := A_le hh hhl hr (hb.2 t ht)
    (show x ∈ Ioo 0 (L-h) from ⟨hx'.1,by linarith [hx'.2]⟩)
  rw [hx.2.2]
  have h₀ := hA 0 (left_mem_Icc.mpr hT.le)
  have h₁ := hA T (right_mem_Icc.mpr hT.le)
  have h₂ (t : ℝ) (ht : |A p h U t x| ≤ h*ρ) :
      |A p h U t x * W h k U t x| ≤ h*ρ* |W h k U t x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  have h₃ : -(∫ t, A p h U t x * D γ h k U t x ∂dx T) ≤
      h*ρ*∫ t, |D γ h k U t x| ∂dx T := by
    rw [← integral_neg,← integral_const_mul]
    refine integral_mono_ae hx.2.1.neg (hi.abs.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hA t (Ioo_subset_Icc_self ht)) (abs_nonneg _)
  unfold D at h₃ ⊢
  linarith only [h₃,(abs_le.mp (h₂ 0 h₀)).1,(abs_le.mp (h₂ T h₁)).2]

theorem pressure_D (hu : Admissible γ L T U) (hh : 0 < h)
    (hk : 0 < k) (hl : h+k < L)
    (hP : (∫ t, ∫ x, |P γ k U t x| ∂dx (L-k) ∂dx T) ≤ J) :
    Integrable (fun z => D γ h k U z.1 z.2) (slab (L-h-k) T) ∧
    (∫ x, ∫ t, |D γ h k U t x| ∂dx T ∂dx (L-h-k)) ≤ 2*J := by
  have hi := pressure_integrable hu hk
  have h₁ := shift_slab hi hh.le (show L-h-k+h ≤ L-k by linarith)
  have h₂ := sub_slab hi (show L-h-k ≤ L-k by linarith)
  have h₃ : Integrable (fun z => D γ h k U z.1 z.2) (slab (L-h-k) T) := h₁.sub h₂
  have : IsFiniteMeasure (dx T) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx (L-k)) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx (L-h-k)) := by unfold dx; infer_instance
  refine ⟨h₃,?_⟩
  rw [← integral_integral_swap (f := fun t x => |D γ h k U t x|) h₃.abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hP zero_le_two)
  rw [← integral_const_mul]
  refine integral_mono_ae h₃.abs.integral_prod_left (hi.abs.integral_prod_left.const_mul _) ?_
  filter_upwards [hi.prod_right_ae] with t ht
  exact (diff_l1 ht (show 0 ≤ L-h-k by linarith) hh.le (by linarith)).2

theorem product_slab (hh : 0 < h) (hk : 0 < k) (hl : h+k < L)
    (hu : Admissible γ L T U) (hb : Budget L T p ρ U) (hr : 0 < ρ) :
    Integrable (fun z => V h U z.1 z.2 * W h k U z.1 z.2) (slab (L-h-k) T) := by
  have : IsFiniteMeasure (dx (L-h-k)) := by unfold dx; infer_instance
  have hm := meanV_slab hk (show k < L by linarith) hr hb
  have hw : Integrable (fun z => W h k U z.1 z.2) (slab (L-h-k) T) :=
    (shift_slab hm hh.le (by linarith)).sub (sub_slab hm (by linarith))
  have hv := sub_slab (velocity_slab hh hu) (sub_le_self (L-h) hk.le)
  refine integrable_of_iterated_bound
    (hv.aestronglyMeasurable.mul hw.aestronglyMeasurable) (hw.abs.const_mul (2*ρ)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h₀ := (velocity_ae hh hr (hb.2 t (Ioo_subset_Icc_self ht))).filter_mono
    (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl (sub_le_self (L-h) hk.le)) le_rfl))
  filter_upwards [h₀] with x hx
  change |V h U t x * W h k U t x| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

theorem product_bound (hg : 1 < γ) (hT : 0 < T)
    (hh : 0 < h) (hk : 0 < k) (hl : h+k < L)
    (hu : Admissible γ L T U) (hb : Budget L T p ρ U) (hr : 0 < ρ)
    (hP : (∫ t, ∫ x, |P γ k U t x| ∂dx (L-k) ∂dx T) ≤ J) :
    (∫ t, ∫ x, V h U t x * W h k U t x ∂dx (L-h-k) ∂dx T) ≤
      2*h*(h+k)*ρ^2 + 2*h*ρ*J := by
  have : IsFiniteMeasure (dx T) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx (L-h-k)) := by unfold dx; infer_instance
  have hv := product_slab hh hk hl hu hb hr
  obtain ⟨hD,hD'⟩ := pressure_D hu hh hk hl hP
  obtain ⟨h₀,h₀'⟩ := (velocity_slice hh hk hl hr (hb.2 0 (left_mem_Icc.mpr hT.le))).2.2
  obtain ⟨h₁,h₁'⟩ := (velocity_slice hh hk hl hr (hb.2 T (right_mem_Icc.mpr hT.le))).2.2
  rw [integral_integral_swap hv]
  have hw : Integrable (fun x => h*ρ*(|W h k U T x| + |W h k U 0 x|)) (dx (L-h-k)) :=
    (h₁.abs.add h₀.abs).const_mul (h*ρ)
  have hz := hD.abs.integral_prod_right.const_mul (h*ρ)
  refine (integral_mono_ae hv.integral_prod_right (hw.add hz) ?_).trans ?_
  · filter_upwards [time_VW hg hT hh hk hl hu hb hr,hD.prod_left_ae] with x hx hdx
    exact hx hdx
  simp only [Pi.add_apply]
  rw [integral_add hw hz,integral_const_mul,integral_const_mul,integral_add h₁.abs h₀.abs]
  have ha := mul_pos hh hr
  linarith only [mul_le_mul_of_nonneg_left h₀' ha.le,mul_le_mul_of_nonneg_left h₁' ha.le,
    mul_le_mul_of_nonneg_left hD' ha.le]

theorem velocity_square_pre (hg : 1 < γ) (hT : 0 < T)
    (hh : 0 < h) (hk : 0 < k) (hl : h+k < L)
    (hu : Admissible γ L T U) (hb : Budget L T p ρ U) (hr : 0 < ρ)
    (hP : (∫ t, ∫ x, |P γ k U t x| ∂dx (L-k) ∂dx T) ≤ J) :
    (∫ t, ∫ x, (V h U t x)^2 ∂dx (L-h-k) ∂dx T) ≤
      2*h*(h+k)*ρ^2 + 2*h*ρ*J + T*(2*ρ*(k*ρ)) := by
  have : IsFiniteMeasure (dx T) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx (L-h-k)) := by unfold dx; infer_instance
  have hV := sub_slab (V_strip hh hr hu hb) (sub_le_self (L-h) hk.le)
  have hW := product_slab hh hk hl hu hb hr
  have hi := hW.integral_prod_left
  have hj := integrable_const (μ := dx T) (2*ρ*(k*ρ))
  refine (integral_mono_ae hV.integral_prod_left (hi.add hj) ?_).trans ?_
  · filter_upwards [hV.prod_right_ae,hW.prod_right_ae,ae_restrict_mem measurableSet_Ioo]
      with t ht ht' ht₀
    have hn := hb.2 t (Ioo_subset_Icc_self ht₀)
    obtain ⟨he,he'⟩ := (velocity_slice hh hk hl hr hn).2.1
    have hd := he.abs.const_mul (2*ρ)
    have h₀ := (velocity_ae hh hr hn).filter_mono
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl (sub_le_self (L-h) hk.le)) le_rfl))
    refine (integral_mono_ae ht (ht'.add hd) ?_).trans ?_
    · filter_upwards [h₀] with x hx
      change (V h U t x)^2 ≤ V h U t x * W h k U t x + 2*ρ* |W h k U t x-V h U t x|
      have h₁ := neg_le_abs (V h U t x * (W h k U t x-V h U t x))
      rw [abs_mul] at h₁
      linarith only [h₁,mul_le_mul_of_nonneg_right hx (abs_nonneg (W h k U t x-V h U t x))]
    change (∫ x, V h U t x * W h k U t x + 2*ρ* |W h k U t x-V h U t x| ∂dx (L-h-k)) ≤ _
    rw [integral_add ht' hd,integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he' (by positivity))
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_const,smul_eq_mul,show (dx T).real Set.univ = T by
    rw [measureReal_def,dx,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hT.le]]
  exact add_le_add (product_bound hg hT hh hk hl hu hb hr hP) le_rfl

end Glass.EntropyLocal12
