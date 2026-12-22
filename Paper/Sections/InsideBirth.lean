import Paper.Sections.InsideSupply

/-! §9.1. Integrating the AD source restricted to groups already inside.
Each AD row has a unique stationary destination, so summation over
destinations counts its source exactly once. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Classical

namespace Glass

variable {L : ℕ} {H w s x h B C V : ℝ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {a : TrialBand (Fin L) .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook (Fin L) κ ν}
    {p : ℝ → Fin L → Fin L → ℝ} {inside : Fin L → ℝ → Prop}

def insideBirth (P : ℝ → ℝ → CrossingBook (Fin L) κ ν) (p : ℝ → Fin L → Fin L → ℝ)
    (inside : Fin L → ℝ → Prop) (H : ℝ) (r : ν) :=
  ∫ t in Icc 0 H, ∫ x, insideSource P p inside r t x

omit [Fintype ν] in
theorem insideSource_bounds {t x : ℝ} (hy : ∀ l i, 0 ≤ (P t x).yad l i) (r : ν) :
    0 ≤ insideSource P p inside r t x ∧ insideSource P p inside r t x ≤ (P t x).source r := by
  have hn (l) : 0 ≤ ∑ i, (P t x).yad l i := Finset.sum_nonneg fun i _ => hy l i
  unfold insideSource CrossingBook.source
  split
  · constructor
    · apply Finset.sum_nonneg
      intro l _
      split
      · exact hn l
      · exact le_rfl
    · apply Finset.sum_le_sum
      intro l _
      split
      · exact le_rfl
      · exact hn l
  · exact ⟨le_rfl,le_rfl⟩

omit [Fintype ν] in
/-- The sign holds for the product measure. No measurability outside
the time interval is required of the entry condition. -/
theorem insideSource_nonneg (hm : MeasurableRows P)
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i, 0 ≤ (P t x).yad l i)
    (r : ν) : ∀ᵐ z ∂(volume.restrict (Icc 0 H)).prod volume,
      0 ≤ insideSource P p inside r z.1 z.2 := by
  have hh : ∀ᵐ z ∂(volume.restrict (Icc 0 H)).prod volume, ∀ l i, 0 ≤ (P z.1 z.2).yad l i := by
    refine ae_all_iff.mpr fun l => ae_all_iff.mpr fun i => ?_
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const (hm.yad l i))).mpr
    exact hy.mono fun _ ht => ht.mono fun _ hx => hx l i
  exact hh.mono fun _ hz => (insideSource_bounds hz r).1

omit [Fintype ν] in
theorem MeasurableRows.insideSource_aesm (hm : MeasurableRows P)
    (he : EntrySystem H p inside) (r : ν) :
    AEStronglyMeasurable (fun z : ℝ × ℝ => insideSource P p inside r z.1 z.2)
      ((volume.restrict (Icc 0 H)).prod volume) := by
  let F := fun z : ℝ × ℝ => if (P z.1 z.2).dest = r then
      ∑ l, if z.1 ∈ Icc 0 H ∧ Entered p inside l z.1 then ∑ i, (P z.1 z.2).yad l i else 0
    else 0
  have hf : Measurable F := by
    apply Measurable.ite (hm.cell r) _ measurable_const
    refine Finset.measurable_fun_sum _ fun l _ => ?_
    exact Measurable.ite (measurable_fst (he.entered_closed l).measurableSet)
      (Finset.measurable_fun_sum _ fun i _ => hm.yad l i) measurable_const
  apply hf.aestronglyMeasurable.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := H)))] with z hz
  change z.1 ∈ Icc 0 H at hz
  simp only [F,insideSource,hz,true_and]

theorem BookTrial.insideSource_integrable (ht : BookTrial a d k P h B) (hm : MeasurableRows P)
    (he : EntrySystem H p inside) (hh : 0 < h) (hB : 0 ≤ B)
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i, 0 ≤ (P t x).yad l i) (r : ν) :
    Integrable (fun z : ℝ × ℝ => insideSource P p inside r z.1 z.2)
      ((volume.restrict (Icc 0 H)).prod volume) := by
  have hi := (ht.drift_split hh hB r ((hm.data a d k ht.ba ht.bd ht.bk).2 r)).2
  apply integrable_of_iterated_bound (hm.insideSource_aesm he r) hi
  filter_upwards [hy] with t hyt
  filter_upwards [hyt] with x hx
  obtain ⟨hn,hl⟩ := insideSource_bounds (p := p) (inside := inside) hx r
  rwa [abs_of_nonneg hn]

omit [Fintype ν] in
theorem insideSource_integral_nonneg
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i, 0 ≤ (P t x).yad l i) (r : ν) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), 0 ≤ ∫ x, insideSource P p inside r t x :=
  hy.mono fun _ ht => integral_nonneg_of_ae (ht.mono fun _ hx => (insideSource_bounds hx r).1)

omit [Fintype ν] in
theorem insideBirth_nonneg
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i, 0 ≤ (P t x).yad l i) (r : ν) :
    0 ≤ insideBirth P p inside H r :=
  integral_nonneg_of_ae (insideSource_integral_nonneg hy r)

omit [Fintype ν] in
theorem insideBirth_swap {r : ν}
    (hi : Integrable (fun z : ℝ × ℝ => insideSource P p inside r z.1 z.2)
      ((volume.restrict (Icc 0 H)).prod volume)) :
    insideBirth P p inside H r = ∫ x, ∫ t in Icc 0 H, insideSource P p inside r t x :=
  integral_integral_swap hi

theorem insideSource_sum (P : ℝ → ℝ → CrossingBook (Fin L) κ ν)
    (p : ℝ → Fin L → Fin L → ℝ) (inside : Fin L → ℝ → Prop) (t x : ℝ) :
    (∑ r, insideSource P p inside r t x) =
      ∑ l, if Entered p inside l t then ∑ i, (P t x).yad l i else 0 := by
  simp [insideSource]

theorem insideBirth_sum
    (hi : ∀ r, Integrable (fun z : ℝ × ℝ => insideSource P p inside r z.1 z.2)
      ((volume.restrict (Icc 0 H)).prod volume)) :
    (∑ r, insideBirth P p inside H r) =
      ∫ t in Icc 0 H, ∫ x, ∑ l, if Entered p inside l t then ∑ i, (P t x).yad l i else 0 := by
  unfold insideBirth
  rw [← integral_finsetSum _ (fun r _ => (hi r).integral_prod_left)]
  apply integral_congr_ae
  have hsp : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ r, Integrable (insideSource P p inside r t) :=
    ae_all_iff.mpr fun r => (hi r).prod_right_ae
  filter_upwards [hsp] with t ht
  rw [← integral_finsetSum _ (fun r _ => ht r)]
  exact integral_congr_ae (Eventually.of_forall fun x => insideSource_sum P p inside t x)

theorem MeshPlan.mass_inside_bound
    {c : ν → ℝ} {J : Finset (Fin L)} {O S : Finset κ}
    {H₀ φ : ℝ → ℝ} [Nonempty (↥S)] {j : ℕ} {r : ν} {i : κ}
    (hm : MeshPlan a d k P c J O φ w)
    (ht : BookTrial a d k P h B) (hk : StationaryFactors k P C V)
    (hc : IsCutProfile H₀) (hg : SharedSpeed a H₀ w)
    (hr : MeshPlan.RoutedRow a d k P c J w h B s x) (hs : s ∈ Icc 0 H)
    (hkd : (P s x).kd r i ≠ 0)
    (hin : Entered (groupWeight H₀ w (fun i => a.X i 0))
      (waveInside (fun k : S => d.X k) H j a.X) ((P s x).payer r) s)
    (hi : Integrable (fun z : ℝ × ℝ => insideSource P (groupWeight H₀ w (fun i => a.X i 0))
      (waveInside (fun k : S => d.X k) H j a.X) r z.1 z.2)
      ((volume.restrict (Icc 0 H)).prod volume))
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i, 0 ≤ (P t x).yad l i) :
    k.m r s ≤ exp (C*V) * insideBirth P (groupWeight H₀ w (fun i => a.X i 0))
      (waveInside (fun k : S => d.X k) H j a.X) H r := by
  let g := groupWeight H₀ w (fun i => a.X i 0)
  let ψ := waveInside (fun k : S => d.X k) H j a.X
  have hn := insideSource_integral_nonneg (p := g) (inside := ψ) hy r
  have hu : IntegrableOn (fun t => ∫ x, insideSource P g ψ r t x) (Icc 0 H) :=
    hi.integral_prod_left
  have hsub : Icc (0:ℝ) s ⊆ Icc 0 H := Icc_subset_Icc_right hs.2
  have hn' := ae_restrict_of_ae_restrict_of_subset hsub hn
  rw [hm.mass_inside ht hk hc hg hr hs hkd hin,intervalIntegral.integral_of_le hs.1,
    ← integral_Icc_eq_integral_Ioc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (setIntegral_mono_set hu hn
    (Eventually.of_forall fun _ h => hsub h)) (exp_pos (C*V)).le)
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg _ ((hu.mono_set hsub).integrable.const_mul _)
  · filter_upwards [hn',ae_restrict_mem measurableSet_Icc] with u hn'' hum
    exact mul_le_mul_of_nonneg_right ((hk r 0 s le_rfl hs.1 hs.2).2 u hum).2 hn''
  · filter_upwards [hn'] with u hn''
    exact mul_nonneg (exp_pos _).le hn''

end Glass
