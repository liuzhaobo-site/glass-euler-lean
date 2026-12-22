import Paper.Sections.Variation
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Dilation of space in the Euler budget. -/
open Set MeasureTheory Filter
open scoped ENNReal
namespace Glass

theorem scale_dx {L a : ℝ} (ha : 0 < a) :
    Measure.map (fun x : ℝ => x/a) (dx (a*L)) = ENNReal.ofReal a • dx L := by
  have h : (fun x : ℝ => x/a) ⁻¹' Ioo (0:ℝ) L = Ioo 0 (a*L) := by
    ext x
    simp only [mem_preimage, mem_Ioo, div_lt_iff₀ ha, lt_div_iff₀ ha, zero_mul, mul_comm L a]
  have hm : Measurable (fun x : ℝ => x/a) := measurable_id.div_const _
  unfold dx
  rw [← h, ← Measure.restrict_map hm measurableSet_Ioo,
    show (fun x : ℝ => x/a) = (fun x => a⁻¹ • x) from
      funext (fun x => by rw [smul_eq_mul, div_eq_mul_inv, mul_comm]),
    Measure.map_addHaar_smul _ (inv_pos.mpr ha).ne', Module.finrank_self, pow_one, inv_inv,
    abs_of_pos ha, Measure.restrict_smul]

theorem scale_ae {L a : ℝ} {P : ℝ → Prop} (ha : 0 < a) (h : ∀ᵐ x ∂dx L, P x) :
    ∀ᵐ x ∂dx (a*L), P (x/a) := by
  have hm : Measurable (fun x : ℝ => x/a) := measurable_id.div_const _
  apply ae_of_ae_map (p := P) hm.aemeasurable
  rw [scale_dx ha]
  exact Measure.ae_smul_measure h _

private theorem scale_emb {a : ℝ} (ha : 0 < a) :
    MeasurableEmbedding (fun x : ℝ => x/a) := by
    rw [show (fun x : ℝ => x/a) = (fun x => a⁻¹ • x) from
      funext (fun x => by rw [smul_eq_mul, div_eq_mul_inv, mul_comm])]
    exact (Homeomorph.smul (Units.mk0 a⁻¹ (inv_pos.mpr ha).ne')).isClosedEmbedding.measurableEmbedding

theorem scale_l1 {L a : ℝ} (ha : 0 < a) (f g : Profile) :
    l1 (a*L) (fun x => f (x/a)) (fun x => g (x/a)) = a * l1 L f g := by
  have h := (scale_emb ha).integral_map (μ := dx (a*L)) (fun x => ‖f x - g x‖)
  rw [scale_dx ha, integral_smul_measure, ENNReal.toReal_ofReal ha.le, smul_eq_mul] at h
  exact h.symm

theorem scale_tv_le {L a : ℝ} (ha : 0 < a) (f : Profile) :
    tv (a*L) (fun x => f (x/a)) ≤ tv L f := by
  have hm : Monotone (fun x : ℝ => x/a) := fun _ _ h => div_le_div_of_nonneg_right h ha.le
  have hx : MapsTo (fun x : ℝ => x/a) (Ioo 0 (a*L)) (Ioo 0 L) := by
    intro x h
    exact ⟨div_pos h.1 ha,(div_lt_iff₀ ha).mpr (by rw [mul_comm]; exact h.2)⟩
  unfold tv
  apply le_iInf
  rintro ⟨g,hg⟩
  have h : SliceEq (a*L) (fun x => f (x/a)) (fun x => g (x/a)) :=
    scale_ae (P := fun x => f x = g x) ha hg
  refine (iInf_le (fun t : {t : Profile // SliceEq (a*L) (fun x => f (x/a)) t} =>
    eVariationOn t.val (Ioo 0 (a*L))) ⟨fun x => g (x/a),h⟩).trans ?_
  exact eVariationOn.comp_le_of_monotoneOn g _ (hm.monotoneOn _) hx

theorem scale_tv {L a : ℝ} (ha : 0 < a) (f : Profile) :
    tv (a*L) (fun x => f (x/a)) = tv L f := by
  refine (scale_tv_le ha f).antisymm ?_
  have h := scale_tv_le (L := a*L) (inv_pos.mpr ha) (fun x => f (x/a))
  simpa only [inv_mul_cancel_left₀ ha.ne', div_inv_eq_mul, mul_div_cancel_right₀ _ ha.ne'] using h

theorem scale_amplitude {L a : ℝ} (ha : 0 < a) (p : State) (f : Profile) :
    eLpNorm (fun x => f (x/a) - p) ∞ (dx (a*L)) =
      eLpNorm (fun x => f x - p) ∞ (dx L) := by
  have h := (scale_emb ha).eLpNorm_map_measure (p := ∞) (μ := dx (a*L))
    (g := fun x => f x - p)
  rw [scale_dx ha, eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr ha).ne'] at h
  simpa [Function.comp_def] using h.symm

theorem scale_near {L r a : ℝ} {p : State} {f : Profile} (ha : 0 < a) (hf : Near L p r f) :
    Near (a*L) p r (fun x => f (x/a)) := by
  have ht := scale_tv (L := L) ha f
  refine ⟨tv_slice_integrable (ht.le.trans ((le_add_left le_rfl).trans hf.2)),?_⟩
  rw [ht,scale_amplitude ha]
  exact hf.2

end Glass
