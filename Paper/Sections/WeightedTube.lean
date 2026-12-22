import Paper.Sections.GapTranslate

/-! §9.3. Integrated transverse mass in a tube about each point of
the first family, weighted by its density. -/
open Set MeasureTheory Function
namespace Glass.TrialBand
variable {ι κ : Type} [Fintype ι] [Fintype κ] {i j : SpeedBand} {H V d : ℝ}
    (F : TrialBand ι i H) (G : TrialBand κ j H)

/-- Translate the second shape. The shift does not affect the speed
separation, the mass bound, or the normalization of any shape. -/
theorem translated_cross (hne : i ≠ j) (hH : 0 ≤ H)
    (hf : F.total H ≤ 2*V) (hg : G.total H ≤ 2*V) (z : ℝ) :
    (∫ t in Icc 0 H, ∫ x, bandDensity F.X F.m F.φ t x *
      bandDensity G.X G.m G.φ t (x+z)) ≤ 8*V^2 := by
  have ht : H ∈ Icc 0 H := right_mem_Icc.mpr hH
  let ψ := fun k y => G.φ k (y+z)
  have he (t x : ℝ) : bandDensity G.X G.m G.φ t (x+z) = bandDensity G.X G.m ψ t x := by
    unfold bandDensity ψ
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show x+z-G.X k t = x-G.X k t+z by ring]
  simp_rw [he]
  exact interaction_from_bands (M := fun l => runningMass (F.m l) H)
    (P := fun l => runningMass (G.m l) H) (ψ := ψ) hne hH F.lip G.lip F.speed G.speed
    F.cont G.cont (fun l => (F.running ht l).1) (fun l => (G.running ht l).1)
    (fun l => (F.running ht l).2) (fun l t h => ⟨G.pos l t h,(G.running ht l).2 t h⟩)
    F.shape F.compact F.nonneg F.prob
    (fun k => (G.shape k).comp (continuous_id.add continuous_const))
    (fun k _ => G.nonneg k _) (fun k => by
      unfold ψ
      rw [integral_add_right_eq_self,G.prob]) hf hg

/-- Compactness of the spatial support of the first family suffices for
joint integrability, with no uniform-in-mesh bound on its pointwise height. -/
theorem tube_integrable (d : ℝ) :
    Integrable (fun p : (ℝ × ℝ) × ℝ =>
      bandDensity F.X F.m F.φ p.1.1 p.1.2 * bandDensity G.X G.m G.φ p.1.1 (p.1.2+p.2))
      (((volume.restrict (Icc 0 H)).prod volume).prod (volume.restrict (Icc (-d) d))) := by
  let S := ⋃ l, (fun z : ℝ × ℝ => z.1 + z.2) ''
    ((F.X l '' Icc 0 H) ×ˢ tsupport (F.φ l))
  have hs : IsCompact S := isCompact_iUnion fun l =>
    ((isCompact_Icc.image_of_continuousOn (F.lip l).continuousOn).prod
      (F.compact l)).image (continuous_fst.add continuous_snd)
  have hzero (t : ℝ) (ht : t ∈ Icc 0 H) (x : ℝ) (hx : x ∉ S) :
      bandDensity F.X F.m F.φ t x = 0 := by
    apply Finset.sum_eq_zero
    intro l _
    have hz : F.φ l (x - F.X l t) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => hx (mem_iUnion.mpr ⟨l, (F.X l t, x - F.X l t),
        ⟨mem_image_of_mem _ ht, h⟩, add_sub_cancel _ _⟩)
    rw [hz,mul_zero]
  let f := fun p : (ℝ × ℝ) × ℝ =>
    bandDensity F.X F.m F.φ p.1.1 p.1.2 * bandDensity G.X G.m G.φ p.1.1 (p.1.2+p.2)
  let K := (Icc (0:ℝ) H ×ˢ S) ×ˢ Icc (-d) d
  let D := (Icc (0:ℝ) H ×ˢ (univ : Set ℝ)) ×ˢ Icc (-d) d
  have hK : IsCompact K := (isCompact_Icc.prod hs).prod isCompact_Icc
  have hD : MeasurableSet D := (measurableSet_Icc.prod MeasurableSet.univ).prod measurableSet_Icc
  have hi : IntegrableOn f K := by
    apply ContinuousOn.integrableOn_compact hK
    have h1 := F.density_continuous.comp (f := Prod.fst) continuousOn_fst
      (show MapsTo Prod.fst K (Icc 0 H ×ˢ univ) from fun _ h => ⟨h.1.1,mem_univ _⟩)
    have h2 := G.density_continuous.comp (f := fun p : (ℝ × ℝ) × ℝ =>
      (p.1.1,p.1.2+p.2)) (by fun_prop)
      (show MapsTo _ K (Icc 0 H ×ˢ univ) from fun _ h => ⟨h.1.1,mem_univ _⟩)
    exact h1.mul h2
  have hj : IntegrableOn f (D \ K) := by
    apply integrableOn_zero.congr_fun _ (hD.diff hK.measurableSet)
    intro p hp
    have hx : p.1.2 ∉ S := fun h => hp.2 ⟨⟨hp.1.1.1,h⟩,hp.1.2⟩
    simp only [f,hzero _ hp.1.1.1 _ hx,zero_mul]
  rw [Measure.restrict_prod_eq_prod_univ,Measure.prod_restrict,← Measure.volume_eq_prod,
    ← Measure.volume_eq_prod]
  exact (hi.union hj).mono_set (show D ⊆ K ∪ (D \ K) from fun p hp =>
    or_iff_not_imp_left.mpr fun h => ⟨hp,h⟩)

/-- For any tube radius, the full transverse term costs at most 16 d V².
Time and space integrability are part of the conclusion. -/
theorem weighted_tube (hne : i ≠ j) (hH : 0 ≤ H) (hd : 0 ≤ d)
    (hf : F.total H ≤ 2*V) (hg : G.total H ≤ 2*V) :
    let U := fun t x => bandDensity F.X F.m F.φ t x *
      (∫ z in -d..d, bandDensity G.X G.m G.φ t (x+z))
    Integrable (uncurry U) ((volume.restrict (Icc 0 H)).prod volume) ∧
    IntegrableOn (fun t => ∫ x, U t x) (Icc 0 H) ∧
      (∫ t in Icc 0 H, ∫ x, U t x) ≤ 16*d*V^2 := by
  intro U
  let f := fun p : ℝ × ℝ => fun z =>
    bandDensity F.X F.m F.φ p.1 p.2 * bandDensity G.X G.m G.φ p.1 (p.2+z)
  let μ := (volume.restrict (Icc (0:ℝ) H)).prod (volume : Measure ℝ)
  let ν := volume.restrict (Icc (-d) d)
  have hd' : -d ≤ d := by linarith
  have hi : Integrable (uncurry f) (μ.prod ν) := F.tube_integrable G d
  have he : uncurry U = fun p => ∫ z, f p z ∂ν := by
    funext p
    simp only [U,uncurry,f,ν]
    rw [intervalIntegral.integral_of_le hd', ← integral_Icc_eq_integral_Ioc, integral_const_mul]
  have hu : Integrable (uncurry U) μ := by rw [he]; exact hi.integral_prod_left
  refine ⟨hu,hu.integral_prod_left,?_⟩
  change (∫ t in Icc 0 H, ∫ x, uncurry U (t,x)) ≤ _
  rw [← integral_prod (uncurry U) hu,he,integral_integral_swap hi]
  refine (integral_mono_ae hi.integral_prod_right (integrable_const (8*V^2)) ?_).trans_eq ?_
  · filter_upwards [hi.prod_left_ae] with z hz
    rw [integral_prod _ hz]
    exact F.translated_cross G hne hH hf hg z
  · unfold ν
    rw [setIntegral_const,Real.volume_real_Icc_of_le hd',smul_eq_mul]
    ring

/-- Equivalent spatial-interval form for estimating off-group density on
an envelope contained in the radius-d neighbourhood of x. -/
theorem weighted_tube_interval (hne : i ≠ j) (hH : 0 ≤ H) (hd : 0 ≤ d)
    (hf : F.total H ≤ 2*V) (hg : G.total H ≤ 2*V) :
    let U := fun t x => bandDensity F.X F.m F.φ t x *
      (∫ y in Ioc (x-d) (x+d), bandDensity G.X G.m G.φ t y)
    Integrable (uncurry U) ((volume.restrict (Icc 0 H)).prod volume) ∧
      (∫ t in (0:ℝ)..H, ∫ x, U t x) ≤ 16*d*V^2 := by
  intro U
  obtain ⟨hi,_,hb⟩ := F.weighted_tube G hne hH hd hf hg
  have h (t x : ℝ) : (∫ z in -d..d, bandDensity G.X G.m G.φ t (x+z)) =
      ∫ y in Ioc (x-d) (x+d), bandDensity G.X G.m G.φ t y := by
    rw [intervalIntegral.integral_comp_add_left,← sub_eq_add_neg,
      intervalIntegral.integral_of_le (by linarith : x-d ≤ x+d)]
  simp_rw [h] at hi hb
  rw [intervalIntegral.integral_of_le hH, ← integral_Icc_eq_integral_Ioc]
  exact ⟨hi,hb⟩

end Glass.TrialBand
