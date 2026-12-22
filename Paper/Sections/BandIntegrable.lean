import Paper.Sections.CrossingBook

/-! Joint integrability on the whole time strip. It suffices for the first
band to have compactly supported shapes. No separation of speeds is needed. -/
open MeasureTheory Set Function
namespace Glass.TrialBand
variable {ι κ : Type} [Fintype ι] [Fintype κ] {i j : SpeedBand} {H : ℝ}
  (F : TrialBand ι i H) (G : TrialBand κ j H)

theorem band_mul_integrable {Q : ℝ × ℝ → ℝ}
    (hQ : ContinuousOn Q (Icc 0 H ×ˢ univ)) :
    Integrable (fun z : ℝ × ℝ => bandDensity F.X F.m F.φ z.1 z.2 * Q z)
      ((volume.restrict (Icc 0 H)).prod volume) := by
  let S := ⋃ l, (fun z : ℝ × ℝ => z.1 + z.2) ''
    ((F.X l '' Icc 0 H) ×ˢ tsupport (F.φ l))
  have hs : IsCompact S := isCompact_iUnion fun l =>
    ((isCompact_Icc.image_of_continuousOn (F.lip l).continuousOn).prod
      (F.compact l)).image (continuous_fst.add continuous_snd)
  have he : (volume.restrict (Icc 0 H)).prod (volume : Measure ℝ) =
      (volume.prod volume).restrict (Icc 0 H ×ˢ (univ : Set ℝ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [he, ← IntegrableOn]
  have hc := (bandDensity_continuous (fun l => (F.lip l).continuousOn) F.cont F.shape).mul hQ
  have hi : IntegrableOn (fun z : ℝ × ℝ => bandDensity F.X F.m F.φ z.1 z.2 * Q z)
      (Icc 0 H ×ˢ S) (volume.prod volume) :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod hs)
      (hc.mono (fun _ h => ⟨h.1, mem_univ _⟩))
  apply hi.of_forall_sdiff_eq_zero (measurableSet_Icc.prod MeasurableSet.univ)
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  have hz (l : ι) : F.φ l (x-F.X l t) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hx ⟨ht.1, mem_iUnion.mpr ⟨l,(F.X l t,x-F.X l t),
      ⟨mem_image_of_mem _ ht.1,h⟩,add_sub_cancel _ _⟩⟩
  simp only [bandDensity,hz,mul_zero,Finset.sum_const_zero,zero_mul]

theorem band_product_integrable :
    Integrable (fun z : ℝ × ℝ => bandDensity F.X F.m F.φ z.1 z.2 *
      bandDensity G.X G.m G.φ z.1 z.2) ((volume.restrict (Icc 0 H)).prod volume) :=
  F.band_mul_integrable
    (bandDensity_continuous (fun l => (G.lip l).continuousOn) G.cont G.shape)

end Glass.TrialBand
