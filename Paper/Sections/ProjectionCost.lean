import Paper.Sections.Mesh
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! §9.2. Radial clipping of a correction, including zero radius, and
the integrated loss over the last generation of cells. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace Glass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Same radial formula as in §6, extended to any real normed space.
For a zero radius the image is the origin, also when the input is zero. -/
def clipBall (R : ℝ) (D : E) : E := (max R 0 / max (max R 0) ‖D‖) • D

theorem clipBall_id {R : ℝ} {D : E} (h : ‖D‖ ≤ R) : clipBall R D = D := by
  by_cases hd : D = 0
  · simp [hd,clipBall]
  have hr := (norm_pos_iff.mpr hd).trans_le h
  rw [clipBall,max_eq_left hr.le,max_eq_left h,div_self hr.ne',one_smul]

theorem clipBall_norm (R : ℝ) (D : E) :
    ‖clipBall R D‖ = min (max R 0) ‖D‖ := by
  have hr := le_max_right R (0:ℝ)
  rcases le_or_gt ‖D‖ (max R 0) with h | h
  · have he := clipBall_id h
    rw [clipBall,max_eq_left hr] at he
    rw [show clipBall R D = D from he,min_eq_right h]
  · rw [clipBall,max_eq_right h.le,norm_smul,
      Real.norm_of_nonneg (div_nonneg hr (norm_nonneg D)),
      div_mul_cancel₀ _ (hr.trans_lt h).ne',min_eq_left h.le]

theorem clipBall_mem {R : ℝ} (hr : 0 ≤ R) (D : E) :
    clipBall R D ∈ closedBall (0 : E) R := by
  rw [mem_closedBall,dist_zero_right,clipBall_norm,max_eq_left hr]
  exact min_le_left _ _

theorem clipBall_continuous : Continuous (fun z : ℝ × E => clipBall z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z.2 = 0
  · change Tendsto _ (𝓝 z) (𝓝 (clipBall z.1 z.2))
    rw [hz,show clipBall z.1 (0 : E) = 0 by simp [clipBall]]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun y : ℝ × E => ‖y.2‖)
    · exact Eventually.of_forall fun y => (clipBall_norm _ _).le.trans (min_le_right _ _)
    · simpa only [hz,norm_zero] using (continuous_snd.norm.tendsto z)
  · have hh : Continuous (fun y : ℝ × E => max y.1 0) := continuous_fst.max continuous_const
    exact (hh.continuousAt.div (hh.max continuous_snd.norm).continuousAt
      ((norm_pos_iff.mpr hz).trans_le (le_max_right _ _)).ne').smul continuous_snd.continuousAt

def projectionLoss (R : ℝ) (D : E) : ℝ := ‖D - clipBall R D‖

theorem projectionLoss_zero {R : ℝ} {D : E} (h : ‖D‖ ≤ R) : projectionLoss R D = 0 := by
  rw [projectionLoss,clipBall_id h,sub_self,norm_zero]

theorem projectionLoss_eq {R : ℝ} (hr : 0 ≤ R) (D : E) :
    projectionLoss R D = max (‖D‖ - R) 0 := by
  rcases le_or_gt ‖D‖ R with h | h
  · rw [projectionLoss_zero h,max_eq_right (sub_nonpos.mpr h)]
  · have hd := hr.trans_lt h
    rw [projectionLoss,clipBall,max_eq_left hr,max_eq_right h.le,
      ← one_smul ℝ D,smul_smul,mul_one,← sub_smul,norm_smul,one_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hd).mpr h.le)),
      sub_mul,one_mul,div_mul_cancel₀ _ hd.ne',max_eq_left (sub_nonneg.mpr h.le)]

theorem projectionLoss_le {R : ℝ} (hr : 0 ≤ R) (D : E) : projectionLoss R D ≤ ‖D‖ := by
  rw [projectionLoss_eq hr]
  exact max_le (sub_le_self _ hr) (norm_nonneg _)

theorem clipBall_nearest {R : ℝ} {Y : E} (hy : Y ∈ closedBall (0 : E) R) (D : E) :
    ‖D - clipBall R D‖ ≤ ‖D-Y‖ := by
  have h : ‖Y‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hy
  rw [← projectionLoss,projectionLoss_eq ((norm_nonneg _).trans h)]
  exact max_le ((sub_le_sub_left h _).trans (norm_sub_norm_le D Y)) (norm_nonneg _)

variable {H C C' V W ω : ℝ}

theorem projection_cell {I : Set ℝ} {Q F : ℝ → ℝ → ℝ}
    (hI : MeasurableSet I) (hi : volume I = ENNReal.ofReal ω) (hω : 0 < ω)
    (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hq : ∀ x ∈ I, IntegrableOn (fun t => Q t x) (Ioo 0 H) ∧
      (∫ t in Ioo 0 H, Q t x) ≤ C'*V)
    (hm : AEStronglyMeasurable (fun z : ℝ × ℝ => F z.2 z.1)
      ((volume.restrict I).prod (volume.restrict (Ioo 0 H))))
    (hn : ∀ t x, 0 ≤ F t x)
    (hb : ∀ x ∈ I, ∀ t ∈ Ioo 0 H, F t x ≤ C * Q t x * W / ω) :
    (∫ x in I, ∫ t in Ioo 0 H, F t x) = (∫ t in Ioo 0 H, ∫ x in I, F t x) ∧
    (∫ x in I, ∫ t in Ioo 0 H, F t x) ≤ C*C'*V*W := by
  let A := C*W/ω
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hC hW) hω.le
  have hb' : ∀ᵐ x ∂volume.restrict I, IntegrableOn (fun t => F t x) (Ioo 0 H) ∧
      (∫ t in Ioo 0 H, F t x) ≤ A*(C'*V) := by
    filter_upwards [ae_restrict_mem hI,hm.prodMk_left] with x hx hmx
    have h : ∀ᵐ t ∂volume.restrict (Ioo 0 H), ‖F t x‖ ≤ A * Q t x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (hn t x)]
      exact (hb x hx t ht).trans_eq (by unfold A; ring)
    have hQ := (hq x hx).1.const_mul A
    have hF := hQ.mono' hmx h
    refine ⟨hF,?_⟩
    refine (integral_mono_ae hF hQ (h.mono fun t ht => (le_abs_self _).trans ht)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hq x hx).2 hA
  have hconst : IntegrableOn (fun _ => A*(C'*V)) I :=
    integrableOn_const (by rw [hi]; exact ENNReal.ofReal_ne_top)
  have hF := (integrable_prod_iff hm).mpr (by
    refine ⟨hb'.mono fun x hx => hx.1,hconst.mono' hm.norm.integral_prod_right' ?_⟩
    filter_upwards [hb'] with x hx
    simp only [Real.norm_of_nonneg (hn _ _),Real.norm_of_nonneg
      (integral_nonneg (fun t => hn t x))]
    exact hx.2)
  refine ⟨integral_integral_swap (f := fun x t => F t x) hF,?_⟩
  refine (integral_mono_ae hF.integral_prod_left hconst (hb'.mono fun x hx => hx.2)).trans_eq ?_
  rw [setIntegral_const,measureReal_def,hi,ENNReal.toReal_ofReal hω.le,smul_eq_mul]
  unfold A
  field_simp

theorem meshCell_volume {n k : ℕ} (hk : 0 < k) (r : ℕ) :
    volume (meshCell n k r) = ENNReal.ofReal (meshWidth n k) := by
  rw [meshCell,Real.volume_Icc,(mesh_geometry n hk).2.2.2 r]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def projectionTotal (R : ι → ℝ → ℝ → ℝ) (D : ι → ℝ → ℝ → E) (t x : ℝ) : ℝ :=
  ∑ i, projectionLoss (R i t x) (D i t x)

theorem projectionTotal_le {R : ι → ℝ → ℝ → ℝ} {D : ι → ℝ → ℝ → E} {t x : ℝ}
    (hr : ∀ i, 0 ≤ R i t x) :
    projectionTotal R D t x ≤ ∑ i, ‖D i t x‖ :=
  Finset.sum_le_sum fun i _ => projectionLoss_le (hr i) _

/-- For each label the input either fits in its ball, or the last-generation
estimate bounds its magnitude by its own density times the common cost. -/
theorem projectionTotal_density {R : ι → ℝ → ℝ → ℝ} {D : ι → ℝ → ℝ → E}
    {q : ι → ℝ} {t x Q : ℝ} (hr : ∀ i, 0 ≤ R i t x)
    (hω : 0 < ω) (hC : 0 ≤ C) (hW : 0 ≤ W) (hq : ∀ i, 0 ≤ q i)
    (hQ : ∑ i, q i ≤ Q)
    (hb : ∀ i, ‖D i t x‖ ≤ R i t x ∨ ‖D i t x‖ ≤ C * q i * W / ω) :
    projectionTotal R D t x ≤ C * Q * W / ω := by
  calc
    _ ≤ ∑ i, C * q i * W / ω := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases hb i with h | h
      · rw [projectionLoss_zero h]
        exact div_nonneg (mul_nonneg (mul_nonneg hC (hq i)) hW) hω.le
      · exact (projectionLoss_le (hr i) _).trans h
    _ ≤ _ := by
      rw [← Finset.sum_div,← Finset.sum_mul,← Finset.mul_sum]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hC) hW) hω.le

theorem projectionTotal_measurable {R : ι → ℝ → ℝ → ℝ} {D : ι → ℝ → ℝ → E}
    (hr : ∀ i t x, 0 ≤ R i t x)
    (hm : ∀ i, Measurable (fun z : ℝ × ℝ => R i z.2 z.1))
    (hd : ∀ i, Measurable (fun z : ℝ × ℝ => ‖D i z.2 z.1‖)) :
    Measurable (fun z : ℝ × ℝ => projectionTotal R D z.2 z.1) := by
  simp only [projectionTotal,projectionLoss_eq (hr _ _ _)]
  exact Finset.measurable_fun_sum _ fun i _ => ((hd i).sub (hm i)).max measurable_const

/-- Integrating on a cell cancels its width in the pointwise bound.
The terminal generation is then summed by its total weight. -/
theorem projection_cost {A M : ℝ} {W : κ → ℝ} {Q : ℝ → ℝ → ℝ} {I : κ → Set ℝ}
    {R : κ → ι → ℝ → ℝ → ℝ} {D : κ → ι → ℝ → ℝ → E}
    (hI : ∀ r, MeasurableSet (I r)) (hi : ∀ r, volume (I r) = ENNReal.ofReal ω)
    (hω : 0 < ω) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hv : 0 ≤ V)
    (hW : ∀ r, 0 ≤ W r) (hs : ∑ r, W r ≤ A*M^2)
    (hq : ∀ r, ∀ x ∈ I r, IntegrableOn (fun t => Q t x) (Ioo 0 H) ∧
      (∫ t in Ioo 0 H, Q t x) ≤ C'*V)
    (hm : ∀ r, AEStronglyMeasurable (fun z : ℝ × ℝ => projectionTotal (R r) (D r) z.2 z.1)
      ((volume.restrict (I r)).prod (volume.restrict (Ioo 0 H))))
    (hb : ∀ r, ∀ x ∈ I r, ∀ t ∈ Ioo 0 H,
      projectionTotal (R r) (D r) t x ≤ C * Q t x * W r / ω) :
    (∑ r, ∫ x in I r, ∫ t in Ioo 0 H, projectionTotal (R r) (D r) t x) =
      (∑ r, ∫ t in Ioo 0 H, ∫ x in I r, projectionTotal (R r) (D r) t x) ∧
    (∑ r, ∫ x in I r, ∫ t in Ioo 0 H, projectionTotal (R r) (D r) t x) ≤
      C*C'*A*V*M^2 := by
  have h (r : κ) := projection_cell (F := projectionTotal (R r) (D r))
    (hI r) (hi r) hω hC (hW r) (hq r) (hm r)
    (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (hb r)
  refine ⟨Finset.sum_congr rfl fun r _ => (h r).1,?_⟩
  refine (Finset.sum_le_sum fun r _ => (h r).2).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C*C'*V)).trans_eq (by ring)

end Glass
