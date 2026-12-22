import Paper.Sections.GapPersistence
import Paper.Sections.Trial

/-! §8.3. Use (8.3) on translates of an edge trajectory to bound the
loss of a same-family gap in the other two finite families. -/
open MeasureTheory Set Function
open scoped NNReal
namespace Glass

variable {ι κ : Type} [Fintype ι] [Fintype κ] {i j j₂ : SpeedBand}
    {H V K : ℝ} {L : ℝ≥0} {d Y : ℝ → ℝ}
    (F : TrialBand ι j H) (G : TrialBand κ j₂ H)

theorem TrialBand.density_continuous :
    ContinuousOn (uncurry (bandDensity F.X F.m F.φ)) (Icc 0 H ×ˢ univ) :=
  bandDensity_continuous (fun l => (F.lip l).continuousOn) F.cont F.shape

theorem TrialBand.density_nonneg (t : ℝ) (ht : t ∈ Icc 0 H) (x : ℝ) :
    0 ≤ bandDensity F.X F.m F.φ t x :=
  Finset.sum_nonneg fun l _ => mul_nonneg (F.pos l t ht) (F.nonneg l _)

theorem TrialBand.translated_integrable (hy : ContinuousOn Y (Icc 0 H)) (z : ℝ) :
    IntegrableOn (fun t => bandDensity F.X F.m F.φ t (Y t+z)) (Icc 0 H) := by
  have hc : ContinuousOn (fun t => bandDensity F.X F.m F.φ t (Y t+z)) (Icc 0 H) :=
    F.density_continuous.comp (f := fun t => (t,Y t+z))
      (continuousOn_id.prodMk (hy.add continuousOn_const)) (fun _ ht => ⟨ht,mem_univ _⟩)
  exact hc.integrableOn_Icc

theorem TrialBand.translate_bound (hne : i ≠ j) (hH : 0 ≤ H)
    (hy : LipschitzOnWith L Y (Icc 0 H)) (hs : InSpeedBand H i Y)
    (hf : F.total H ≤ 2*V) (z : ℝ) :
    (∫ t in Icc 0 H, bandDensity F.X F.m F.φ t (Y t+z)) ≤ 4*V := by
  have hb := F.running (right_mem_Icc.mpr hH)
  exact transverse_from_bands (M := fun l => runningMass (F.m l) H)
    hne hH hy hs F.lip F.speed F.shape F.nonneg F.prob F.cont
    (fun l => (hb l).1) (fun l => (hb l).2) hf z

theorem TrialBand.translate_pair (hij : i ≠ j) (hik : i ≠ j₂) (hH : 0 ≤ H)
    (hy : LipschitzOnWith L Y (Icc 0 H)) (hs : InSpeedBand H i Y)
    (hf : F.total H ≤ 2*V) (hg : G.total H ≤ 2*V) (z : ℝ) :
    (∫ t in Icc 0 H, bandDensity F.X F.m F.φ t (Y t+z) +
      bandDensity G.X G.m G.φ t (Y t+z)) ≤ 8*V := by
  rw [integral_add (F.translated_integrable hy.continuousOn z)
    (G.translated_integrable hy.continuousOn z)]
  exact (add_le_add (F.translate_bound hij hH hy hs hf z)
    (G.translate_bound hik hH hy hs hg z)).trans_eq (by ring)

/-- No separate assumption on translated density integrals is needed.
Both transverse bands may contain ordinary as well as principal labels. -/
theorem gap_from_bands (hij : i ≠ j) (hik : i ≠ j₂) (hH : 0 ≤ H)
    (hK : 0 ≤ K) (hsmall : 8*K*V ≤ 1/2)
    (ha : AbsolutelyContinuousOnInterval d 0 H) (hd : ∀ t ∈ Icc 0 H, 0 ≤ d t)
    (hy : LipschitzOnWith L Y (Icc 0 H)) (hs : InSpeedBand H i Y)
    (hf : F.total H ≤ 2*V) (hg : G.total H ≤ 2*V)
    (hder : ∀ᵐ t ∂volume.restrict (Icc 0 H),
      -K * (∫ z in (0:ℝ)..d t, bandDensity F.X F.m F.φ t (Y t+z) +
        bandDensity G.X G.m G.φ t (Y t+z)) ≤ deriv d t) :
    ∀ t ∈ Icc 0 H, d 0/2 ≤ d t := by
  have hv : 0 ≤ V := by linarith only [hf,F.nonneg_total (right_mem_Icc.mpr hH)]
  exact gap_persistence
    (Q := fun t x => bandDensity F.X F.m F.φ t x + bandDensity G.X G.m G.φ t x)
    hH hK (by positivity : 0 ≤ 8*V) (by linarith only [hsmall]) ha hd hy.continuousOn
    (F.density_continuous.add G.density_continuous)
    (fun t ht x => add_nonneg (F.density_nonneg t ht x) (G.density_nonneg t ht x))
    (fun z _ => F.translate_pair G hij hik hH hy hs hf hg z) hder

end Glass
