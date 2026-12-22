import Paper.Sections.CutTransport
import Paper.Sections.CompatAnchor

/-! §9.3. Combine increments on the physical interval and use the
weighted zero mean to control the compatibility error. -/
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator
namespace Glass.PrimitiveBound
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {f g E Z : ℝ → GasMatrix} {A : GasMatrix} {D D' B : ℝ}

theorem of_integrable (hf : IntegrableOn f (Ioo 0 1)) :
    PrimitiveBound f (∫ x in Ioo (0:ℝ) 1, ‖f x‖) := by
  let P := fun x => ∫ z in (0:ℝ)..x, f z
  have h₀ := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hf
  have hc : ContinuousOn P (uIcc 0 1) :=
    intervalIntegral.continuousOn_primitive_interval' h₀ left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hc
  have hp : IntegrableOn P (Ioo 0 1) := hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi (x) (hx : x ∈ Ioo (0:ℝ) 1) : IntervalIntegrable f volume 0 x :=
    h₀.mono_set (uIcc_subset_uIcc_left
      (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hx))
  refine ⟨P,hp,?_,fun x hx y hy => intervalIntegral.integral_interval_sub_left (hi x hx) (hi y hy)⟩
  let M := ∫ x in Ioo (0:ℝ) 1, ‖f x‖
  have hconst : (∫ _ in Ioo (0:ℝ) 1, M) = M := by
    rw [setIntegral_const,show volume.real (Ioo (0:ℝ) 1) = 1 by simp [Measure.real],one_smul]
  refine le_trans ?_ hconst.le
  apply integral_mono_ae hp.norm (integrable_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [show P x = ∫ z in Ioo (0:ℝ) x, f z by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hx.1.le]]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_set hf.norm (Eventually.of_forall fun _ => norm_nonneg _)
      (Ioo_subset_Ioo le_rfl hx.2.le).eventuallySubset)

private theorem between {x y : ℝ} (hf : IntegrableOn f (Ioo 0 1))
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) : IntervalIntegrable f volume y x := by
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hf).mono_set ?_
  rw [uIcc_of_le zero_le_one]
  exact uIcc_subset_Icc (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hx)

theorem add (hp : PrimitiveBound f D) (hq : PrimitiveBound g D')
    (hf : IntegrableOn f (Ioo 0 1)) (hg : IntegrableOn g (Ioo 0 1)) :
    PrimitiveBound (fun x => f x + g x) (D + D') := by
  obtain ⟨P,hP,hp,hf'⟩ := hp
  obtain ⟨Q,hQ,hq,hg'⟩ := hq
  refine ⟨fun x => P x + Q x,hP.add hQ,?_,?_⟩
  · refine (integral_mono (hP.add hQ).norm (hP.norm.add hQ.norm)
      (fun x => norm_add_le (P x) (Q x))).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hP.norm hQ.norm]
    exact add_le_add hp hq
  intro x hx y hy
  rw [intervalIntegral.integral_add (between hf hx hy) (between hg hx hy),
    ← hf' x hx y hy,← hg' x hx y hy]
  exact add_sub_add_comm _ _ _ _

theorem neg (hp : PrimitiveBound f D) : PrimitiveBound (fun x => -f x) D := by
  obtain ⟨P,hP,hp,hf⟩ := hp
  refine ⟨fun x => -P x,hP.neg,by simpa only [norm_neg] using hp,?_⟩
  intro x hx y hy
  rw [intervalIntegral.integral_neg,← hf x hx y hy]
  rw [neg_sub_neg,neg_sub]

theorem sub (hp : PrimitiveBound f D) (hq : PrimitiveBound g D')
    (hf : IntegrableOn f (Ioo 0 1)) (hg : IntegrableOn g (Ioo 0 1)) :
    PrimitiveBound (fun x => f x - g x) (D + D') := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg hf hg.neg

theorem congr (hp : PrimitiveBound f D) (he : f =ᵐ[dx 1] g) : PrimitiveBound g D := by
  obtain ⟨P,hP,hp,hf⟩ := hp
  refine ⟨P,hP,hp,fun x hx y hy => (hf x hx y hy).trans ?_⟩
  apply intervalIntegral.integral_congr_ae_restrict
  apply ae_restrict_of_ae_restrict_of_subset _ he
  intro z hz
  have hu := uIoc_subset_uIcc hz
  exact ⟨lt_of_lt_of_le (lt_min hy.1 hx.1) hu.1,lt_of_le_of_lt hu.2 (max_lt hy.2 hx.2)⟩

theorem anchor (hp : PrimitiveBound f D) (hz : IntegrableOn Z (Ioo 0 1))
    (hzero : (∫ y in Ioo (0:ℝ) 1, E y * Z y) = 0)
    (ha : (∫ y in Ioo (0:ℝ) 1, Z y) = A) (hu : IsUnit A)
    (hZ : ∀ y ∈ Ioo (0:ℝ) 1, ‖Z y‖ ≤ B) (hA : ‖A⁻¹‖ ≤ B)
    (he : IntegrableOn E (Ioo 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, E x - E y = ∫ z in y..x, f z) :
    (∫ x in Ioo (0:ℝ) 1, ‖E x‖) ≤ 2*B^2*D := by
  obtain ⟨P,hP,hp,hf⟩ := hp
  have hi : IntegrableOn (fun y => E y * Z y) (Ioo 0 1) :=
    he.integrable.mul_bdd hz.aestronglyMeasurable (c := B)
      (ae_restrict_of_forall_mem measurableSet_Ioo hZ)
  exact (compat_anchor_l1 hz hi hzero ha hu hZ hA he hP
    (fun x hx y hy => (hd x hx y hy).trans (hf x hx y hy).symm)).trans
      (mul_le_mul_of_nonneg_left hp (by positivity))

end Glass.PrimitiveBound
