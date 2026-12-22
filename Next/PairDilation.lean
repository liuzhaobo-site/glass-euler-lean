import Paper.Sections.SpaceScale
import Next.PairNorm
import Mathlib.MeasureTheory.Group.MeasurableEquiv

open Set MeasureTheory
open scoped ENNReal
namespace Glass

private theorem dilation_maps {a L : ℝ} (ha : 0 < a) :
    MapsTo (fun x : ℝ => x/a) (Ioo 0 (a*L)) (Ioo 0 L) := by
  intro x hx
  exact ⟨div_pos hx.1 ha, (div_lt_iff₀ ha).mpr (by rw [mul_comm]; exact hx.2)⟩

private theorem dilation_variation {E : Type*} [MetricSpace E] {a L : ℝ}
    (ha : 0 < a) (f : ℝ → E) :
    eVariationOn (fun x => f (x/a)) (Ioo 0 (a*L)) ≤ eVariationOn f (Ioo 0 L) :=
  eVariationOn.comp_le_of_monotoneOn f (fun x => x/a)
    (fun _ _ _ _ h => div_le_div_of_nonneg_right h ha.le) (dilation_maps ha)

private theorem tv2_scale_le {L a : ℝ} (ha : 0 < a) (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    tv2 (a*L) (fun x => f (x/a)) ≤ tv2 L f := by
  unfold tv2
  apply le_iInf
  rintro ⟨g,hg⟩
  have h : (fun x => f (x/a)) =ᵐ[dx (a*L)] (fun x => g (x/a)) :=
    scale_ae (P := fun x => f x = g x) ha hg
  exact (iInf_le (fun t : {t : ℝ → EuclideanSpace ℝ (Fin 2) //
      (fun x => f (x/a)) =ᵐ[dx (a*L)] t} => eVariationOn t.val (Ioo 0 (a*L)))
    ⟨fun x => g (x/a),h⟩).trans (dilation_variation ha g)

theorem tv2_scale {L a : ℝ} (ha : 0 < a) (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    tv2 (a*L) (fun x => f (x/a)) = tv2 L f := by
  refine (tv2_scale_le ha f).antisymm ?_
  have h := tv2_scale_le (L := a*L) (inv_pos.mpr ha) (fun x => f (x/a))
  simpa only [inv_mul_cancel_left₀ ha.ne', div_inv_eq_mul, mul_div_cancel_right₀ _ ha.ne'] using h

/-- Dilation preserves the Euclidean acoustic budget, with no finiteness
or measurability hypothesis on the data. -/
theorem pair_dilation {a : ℝ} (ha : 0 < a) (γ : ℝ) (p : State) (f : Profile) :
    eLpNorm (fun x => p2 γ (f (x/a)) - p2 γ p) ∞ (dx a) +
      tv2 a (fun x => p2 γ (f (x/a)) - p2 γ p) =
    eLpNorm (fun x => p2 γ (f x) - p2 γ p) ∞ (dx 1) +
      tv2 1 (fun x => p2 γ (f x) - p2 γ p) := by
  let w := fun x => p2 γ (f x) - p2 γ p
  have he : MeasurableEmbedding (fun x : ℝ => x/a) := by
    simp only [div_eq_mul_inv]
    exact measurableEmbedding_mulRight₀ (inv_ne_zero ha.ne')
  have h := he.eLpNorm_map_measure (p := ∞) (μ := dx (a*1)) (g := w)
  rw [scale_dx ha, eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr ha).ne'] at h
  simpa [Function.comp_def, w] using
    congrArg₂ (· + ·) h.symm (tv2_scale (L := 1) ha w)

/-- Pull back a particular scalar representative and its pointwise
amplitude-plus-variation budget. -/
theorem scalar_dilation {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ} {B : ℝ≥0∞}
    (hf : f =ᵐ[dx 1] g)
    (hb : (⨆ x ∈ Ioo 0 1, ENNReal.ofReal |g x|) + eVariationOn g (Ioo 0 1) ≤ B) :
    (fun x => f (x/a)) =ᵐ[dx a] (fun x => g (x/a)) ∧
    (⨆ x ∈ Ioo 0 a, ENNReal.ofReal |g (x/a)|) +
      eVariationOn (fun x => g (x/a)) (Ioo 0 a) ≤ B := by
  have he := scale_ae (L := 1) (P := fun x => f x = g x) ha hf
  have hm := dilation_maps (L := 1) ha
  have ht := dilation_variation (L := 1) ha g
  rw [mul_one] at he hm ht
  refine ⟨he, (add_le_add ?_ ht).trans hb⟩
  exact iSup_le fun x => iSup_le fun hx => le_iSup₂_of_le (x/a) (hm hx) le_rfl

end Glass
