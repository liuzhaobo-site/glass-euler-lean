import Next.PairNorm
import Paper.Sections.Variation

open Set MeasureTheory
open scoped ENNReal
namespace Glass

private theorem right_window_maps :
    MapsTo (fun x : ℝ => x+1) (Ioo 0 1) (Ioo 0 2) := by
  intro x hx
  exact ⟨add_pos hx.1 zero_lt_one, by linarith only [hx.2]⟩

theorem right_window_ae {P : ℝ → Prop} (h : ∀ᵐ x ∂dx 2, P x) :
    ∀ᵐ x ∂dx 1, P (x+1) :=
  ((measurePreserving_add_right volume (1:ℝ)).quasiMeasurePreserving.restrict
    right_window_maps).ae h

/-- Translation onto the right half of the observation interval contracts
the essential supremum, without requiring a measurable representative. -/
theorem right_window_amplitude {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    eLpNorm (fun x => f (x+1)) ∞ (dx 1) ≤ eLpNorm f ∞ (dx 2) := by
  have hm := measurePreserving_add_right volume (1:ℝ)
  have hle : (dx 1).map (fun x => x+1) ≤ dx 2 := by
    refine (Measure.map_mono (volume.restrict_mono_set right_window_maps.subset_preimage)
      hm.measurable).trans_eq ?_
    rw [← Measure.restrict_map hm.measurable measurableSet_Ioo, hm.map_eq]
    rfl
  have he : MeasurableEmbedding (fun x : ℝ => x+1) :=
    (Homeomorph.addRight (1:ℝ)).isClosedEmbedding.measurableEmbedding
  exact (he.eLpNorm_map_measure (g := f) (p := ∞) (μ := dx 1)).symm.trans_le
    (eLpNorm_mono_measure f hle)

private theorem right_window_variation {E : Type*} [MetricSpace E] (f : ℝ → E) :
    (⨅ g : {g : ℝ → E // (fun x => f (x+1)) =ᵐ[dx 1] g}, eVariationOn g.val (Ioo 0 1)) ≤
      ⨅ g : {g : ℝ → E // f =ᵐ[dx 2] g}, eVariationOn g.val (Ioo 0 2) := by
  apply le_iInf
  rintro ⟨g,hg⟩
  have he : (fun x => f (x+1)) =ᵐ[dx 1] (fun x => g (x+1)) :=
    right_window_ae (P := fun x => f x = g x) hg
  refine (iInf_le (fun u : {u : ℝ → E // (fun x => f (x+1)) =ᵐ[dx 1] u} =>
    eVariationOn u.val (Ioo 0 1)) ⟨fun x => g (x+1),he⟩).trans ?_
  exact eVariationOn.comp_le_of_monotoneOn g (fun x => x+1)
    (fun _ _ _ _ h => add_le_add_left h _) right_window_maps

theorem right_window_tv (f : Profile) : tv 1 (fun x => f (x+1)) ≤ tv 2 f :=
  right_window_variation f

theorem right_window_tv2 (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    tv2 1 (fun x => f (x+1)) ≤ tv2 2 f := right_window_variation f

theorem right_window_pair (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    eLpNorm (fun x => f (x+1)) ∞ (dx 1) + tv2 1 (fun x => f (x+1)) ≤
      eLpNorm f ∞ (dx 2) + tv2 2 f :=
  add_le_add (right_window_amplitude f) (right_window_tv2 f)

theorem right_window_near {p : State} {ρ : ℝ} {f : Profile} (h : Near 2 p ρ f) :
    Near 1 p ρ (fun x => f (x+1)) := by
  refine ⟨?_, (add_le_add (right_window_amplitude (fun x => f x - p))
    (right_window_tv f)).trans h.2⟩
  simpa only [show (2:ℝ)-1 = 1 by norm_num] using shifted_slice_integrable zero_le_one h.1

end Glass
