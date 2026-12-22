import PressureShift12

/-! Fubini in a moving spatial window.  Joint measurability follows
from an explicit measure-preserving shear before restriction. -/
noncomputable section
open Set Real MeasureTheory Filter Metric
namespace Glass.EntropyLocal12

variable {γ L T w J : ℝ} {U : Path}

theorem shifted_measurable (hu : Admissible γ L T U) :
    AEStronglyMeasurable (fun z : ℝ × ℝ × ℝ => U z.2.1 (z.2.2 + z.1))
      ((dx w).prod (slab (L-w) T)) := by
  let g := fun h : ℝ => Prod.map (id : ℝ → ℝ) (fun x : ℝ => x+h)
  have h₁ (h : ℝ) : MeasurePreserving (g h) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (measurePreserving_add_right volume h)
  have hm : Measurable (Function.uncurry g) :=
    measurable_snd.fst.prodMk (measurable_snd.snd.add measurable_fst)
  have hs := (MeasurePreserving.id (volume : Measure ℝ)).skew_product hm
    (Eventually.of_forall fun h => (h₁ h).map_eq)
  have ht : MapsTo (fun z : ℝ × ℝ × ℝ => g z.1 z.2)
      (Ioo 0 w ×ˢ strip (L-w) T) (strip L T) := by
    intro z hz
    exact ⟨hz.2.1,add_pos hz.2.2.1 hz.1.1,
      (add_lt_add hz.2.2.2 hz.1.2).trans_eq (sub_add_cancel L w)⟩
  rw [dx,slab_eq,Measure.prod_restrict]
  exact hu.1.comp_quasiMeasurePreserving
    ((Measure.quasiMeasurePreserving_snd.comp hs.quasiMeasurePreserving).restrict ht)

def window (w : ℝ) (G : State → State → ℝ) (U : Path) (z : ℝ × ℝ) :=
  ∫ h, G (U z.1 (z.2+h)) (U z.1 z.2) ∂dx w

theorem window_bound (hu : Admissible γ L T U) (hw : 0 < w)
    {G : State → State → ℝ} (hm : Measurable (Function.uncurry G))
    (hn : ∀ a b, 0 ≤ G a b)
    (hB : ∀ h ∈ Ioo 0 w,
      Integrable (fun z => G (U z.1 (z.2+h)) (U z.1 z.2)) (slab (L-w) T) ∧
      (∫ t, ∫ x, G (U t (x+h)) (U t x) ∂dx (L-w) ∂dx T) ≤ J) :
    Integrable (window w G U) (slab (L-w) T) ∧
      (∫ t, ∫ x, window w G U (t,x) ∂dx (L-w) ∂dx T) ≤ w*J := by
  let F := fun z : ℝ × ℝ × ℝ => G (U z.2.1 (z.2.2+z.1)) (U z.2.1 z.2.2)
  let μ := slab (L-w) T
  have : IsFiniteMeasure (dx w) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx T) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx (L-w)) := by unfold dx; infer_instance
  have : IsFiniteMeasure μ := by unfold μ slab; infer_instance
  have hs : AEStronglyMeasurable (fun z : ℝ × ℝ => U z.1 z.2) μ := by
    rw [show μ = volume.restrict (strip (L-w) T) from slab_eq _ _]
    exact hu.1.mono_measure (Measure.restrict_mono
      (Set.prod_mono (Subset.refl _) (Ioo_subset_Ioo le_rfl (sub_le_self L hw.le))) le_rfl)
  have hs₂ : AEStronglyMeasurable (fun z : ℝ × ℝ × ℝ => U z.2.1 z.2.2)
      ((dx w).prod μ) := hs.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hf : AEStronglyMeasurable F ((dx w).prod μ) :=
    (hm.comp_aemeasurable ((shifted_measurable (w := w) hu).aemeasurable.prodMk
      hs₂.aemeasurable)).aestronglyMeasurable
  have hF (z : ℝ × ℝ × ℝ) : 0 ≤ F z := hn _ _
  have h₁ : ∀ᵐ h ∂dx w, (∫ z, F (h,z) ∂μ) ≤ J := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
    exact le_trans (integral_prod _ (hB h hh).1).le (hB h hh).2
  have h₂ : Integrable F ((dx w).prod μ) := by
    refine (integrable_prod_iff hf).mpr ⟨?_,(integrable_const J).mono'
      hf.norm.integral_prod_right' ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
      exact (hB h hh).1
    filter_upwards [h₁] with h hh
    have he (z : ℝ × ℝ) : ‖F (h,z)‖ = F (h,z) := by
      rw [Real.norm_eq_abs,abs_of_nonneg (hF _)]
    simp only [he]
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun z => hF (h,z)))]
    exact hh
  refine ⟨h₂.integral_prod_right,?_⟩
  have he : (dx w).real Set.univ = w := by
    rw [measureReal_def,dx,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,
      ENNReal.toReal_ofReal hw.le]
  have h₃ := integral_mono_ae h₂.integral_prod_left (integrable_const J) h₁
  rw [integral_const,smul_eq_mul,he,← integral_prod _ h₂,integral_prod_symm _ h₂] at h₃
  exact (integral_prod _ h₂.integral_prod_right).ge.trans h₃

end Glass.EntropyLocal12
