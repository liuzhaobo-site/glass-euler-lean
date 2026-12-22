import Paper.Sections.BookTrial
import Paper.Sections.BandIntegrable

/-! §8.2. The three rate integrals follow from the row rules, the trial
densities, and joint a.e. measurability. In reversing Fubini we first
replace both the integrand and its majorant by measurable representatives. -/
open MeasureTheory Filter Set
namespace Glass

theorem integrable_of_iterated_bound {μ ν : Measure ℝ} [SFinite ν] {f g : ℝ × ℝ → ℝ}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (hg : Integrable g (μ.prod ν))
    (hb : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, |f (t,x)| ≤ g (t,x)) : Integrable f (μ.prod ν) := by
  have hm := hg.aestronglyMeasurable
  have h : ∀ᵐ z ∂μ.prod ν, ‖hf.mk f z‖ ≤ hm.mk g z := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le
      hf.stronglyMeasurable_mk.measurable.norm hm.stronglyMeasurable_mk.measurable)).mpr
    filter_upwards [hb,Measure.ae_ae_of_ae_prod hf.ae_eq_mk,
      Measure.ae_ae_of_ae_prod hm.ae_eq_mk] with t ht he he'
    filter_upwards [ht,he,he'] with x hx h₁ h₂
    rwa [← h₁,← h₂,Real.norm_eq_abs]
  apply hg.mono' hf
  filter_upwards [h,hf.ae_eq_mk,hm.ae_eq_mk] with z hz h₁ h₂
  rwa [h₁,h₂]

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H h B : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

private theorem share_sum_density {i j : SpeedBand}
    (F : TrialBand ι i H) (G : TrialBand κ j H) {t x : ℝ} (ht : t ∈ Icc 0 H)
    (hh : 0 < h) (hB : 0 ≤ B) {l : ι} {u : κ → ℝ}
    (hs : ∀ r, AcousticShare h B (F.labelDensity t x l) (G.labelDensity t x r) (u r)) :
    |∑ r, u r| ≤ 2*B/h * (bandDensity F.X F.m F.φ t x * bandDensity G.X G.m G.φ t x) := by
  have h₁ : F.labelDensity t x l ≤ bandDensity F.X F.m F.φ t x :=
    Finset.single_le_sum (f := F.labelDensity t x) (fun r _ => F.density_pos ht x r)
      (Finset.mem_univ l)
  have h₂ : 0 ≤ bandDensity G.X G.m G.φ t x :=
    Finset.sum_nonneg fun r _ => G.density_pos ht x r
  apply (share_sum G ht hh hB (F.density_pos ht x l) hs).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ h₂) (by positivity)

theorem BookRows.trial (hr : BookRows a d k P h B) (hh : 0 < h) (hB : 0 ≤ B)
    (ba : a.Balances (spaceRate P ∘ la)) (bd : d.Balances (spaceRate P ∘ ld))
    (bk : k.Balances (spaceRate P ∘ lk))
    (rate : ∀ n, AEStronglyMeasurable (fun z : ℝ × ℝ => (P z.1 z.2).rate n)
      ((volume.restrict (Icc 0 H)).prod volume))
    (gain : ∀ l, AEStronglyMeasurable (fun z : ℝ × ℝ => (P z.1 z.2).gain l)
      ((volume.restrict (Icc 0 H)).prod volume))
    (input : ∀ i, AEStronglyMeasurable (fun z : ℝ × ℝ => (P z.1 z.2).input i)
      ((volume.restrict (Icc 0 H)).prod volume)) :
    BookTrial a d k P h B := by
  refine ⟨hr,ba,bd,bk,fun n => ?_,fun l => ?_,fun i => ?_⟩
  · apply integrable_of_iterated_bound (rate n)
      ((((a.band_product_integrable d).add (a.band_product_integrable k)).add
        (k.band_product_integrable d)).const_mul (spendCoeff h B))
    filter_upwards [hr,ae_restrict_mem measurableSet_Icc] with t ht ht'
    filter_upwards [ht] with x hx
    obtain ⟨_,_,_,_,hc⟩ := hx
    have hcost := hc.costCell.cost hh hB (a.density_pos ht' x)
      (d.density_pos ht' x) (k.density_pos ht' x)
    exact (Finset.single_le_sum (f := fun j => |(P t x).rate j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ n)).trans hcost
  · apply integrable_of_iterated_bound (gain l)
      (((a.band_product_integrable d).const_mul (2*B/h)).add
        ((a.band_product_integrable k).const_mul (2*B/h)))
    filter_upwards [hr,ae_restrict_mem measurableSet_Icc] with t ht ht'
    filter_upwards [ht] with x hx
    obtain ⟨_,_,_,_,hc⟩ := hx
    obtain ⟨h₁,h₂⟩ := hc.gainShare (a.density_pos ht' x) (d.density_pos ht' x)
      (k.density_pos ht' x) l
    exact (abs_add_le _ _).trans (add_le_add (share_sum_density a d ht' hh hB h₁)
      (share_sum_density a k ht' hh hB h₂))
  · apply integrable_of_iterated_bound (input i)
      (((d.band_product_integrable a).const_mul (2*B/h)).add
        ((d.band_product_integrable k).const_mul (2*B/h)))
    filter_upwards [hr,ae_restrict_mem measurableSet_Icc] with t ht ht'
    filter_upwards [ht] with x hx
    obtain ⟨_,_,_,_,hc⟩ := hx
    obtain ⟨h₁,h₂⟩ := hc.inputShare (a.density_pos ht' x) (d.density_pos ht' x)
      (k.density_pos ht' x) i
    exact (abs_add_le _ _).trans (add_le_add (share_sum_density d a ht' hh hB h₁)
      (share_sum_density d k ht' hh hB h₂))

end Glass
