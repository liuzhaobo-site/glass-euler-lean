import Paper.Sections.BookStationary
import Paper.Sections.TotalStrength
import Paper.Sections.BandIntegrable
import Paper.Sections.Refined

/-! §8.2. Refined stationary mass estimate. The stationary terms from
the last two systems are absorbed using the smallness of B V. -/
open MeasureTheory Filter Set
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H V h B C D K : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

theorem BookTrial.stationaryRates (ht : BookTrial a d k P h B)
    (hh : 0 < h) (hB : 0 ≤ B)
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i,
      |(P t x).yad l i| ≤ D * (a.labelDensity t x l * d.labelDensity t x i)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), (∑ r, |spaceRate P (lk r) t|) ≤
      D * a.overlap d t + 36*B * k.overlap a t + 36*B * k.overlap d t := by
  have hi : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ r,
      Integrable (fun x => (P t x).rate (lk r)) :=
    ae_all_iff.mpr fun r => (ht.rate (lk r)).prod_right_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,ht.rows,hy,hi,
    (a.band_product_integrable d).prod_right_ae,
    (k.band_product_integrable a).prod_right_ae,
    (k.band_product_integrable d).prod_right_ae] with t hmem hr hy' hi' iad ika ikd
  have h₁ := iad.const_mul D
  have h₂ := ika.const_mul (36*B)
  have h₃ := ikd.const_mul (36*B)
  refine (TrialBand.space_abs_sum (f := fun r x => (P t x).rate (lk r)) hi').trans ?_
  have h := integral_mono_ae
    (integrable_finsetSum Finset.univ (fun r _ => (hi' r).abs))
    ((h₁.add h₂).add h₃) (by
      filter_upwards [hr,hy'] with x hx hyx
      obtain ⟨_,_,_,_,hc⟩ := hx
      exact hc.stationary hh hB (a.density_pos hmem x) (d.density_pos hmem x)
        (k.density_pos hmem x) hyx)
  rw [integral_add' (h₁.add h₂) h₃,integral_add' h₁ h₂,integral_const_mul,
    integral_const_mul,integral_const_mul] at h
  exact h

theorem BookTrial.stationaryCross (ht : BookTrial a d k P h B) (hH : 0 ≤ H)
    (hh : 0 < h) (hB : 0 ≤ B) (hz : ∀ r, k.m r 0 = 0)
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i,
      |(P t x).yad l i| ≤ D * (a.labelDensity t x l * d.labelDensity t x i)) :
    k.total H ≤ D * a.cross d H + 36*B * k.cross a H + 36*B * k.cross d H := by
  have h₁ := (a.overlap_integrable d).const_mul D
  have h₂ := (k.overlap_integrable a).const_mul (36*B)
  have h₃ := (k.overlap_integrable d).const_mul (36*B)
  have h := integral_mono_ae
    (integrable_finsetSum Finset.univ (fun r _ => (ht.bk.1 r).abs))
    ((h₁.add h₂).add h₃) (ht.stationaryRates hh hB hy)
  rw [integral_finsetSum _ (fun r _ => (ht.bk.1 r).abs),
    integral_add' (h₁.add h₂) h₃, integral_add' h₁ h₂, integral_const_mul,
    integral_const_mul, integral_const_mul] at h
  have h0 : k.total 0 = 0 := by simp [TrialBand.total,runningMass,hz]
  have hk := k.balance_total ht.bk (right_mem_Icc.mpr hH)
  rw [h0,zero_add] at hk
  exact hk.trans h

theorem BookTrial.refinedStationary (ht : BookTrial a d k P h B)
    (hs : TotalStrength a d k P C K V)
    (hH : 0 ≤ H) (hh : 0 < h) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (he : Real.exp (K*V) ≤ 2) (hsmall : 288*B*V ≤ 1/2)
    (hz : ∀ r, k.m r 0 = 0) (hD : 0 ≤ D)
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i,
      |(P t x).yad l i| ≤ D*V^2 * (a.labelDensity t x l * d.labelDensity t x i)) :
    k.total H ≤ 16*D*V^3 * ∑ l, a.m l 0 := by
  have had := (a.cross_linear d (fun h => by cases h) hH hs.bands.td).trans
    (mul_le_mul_of_nonneg_left (hs.initialA hH he) (by positivity))
  have hka := k.cross_linear a (fun h => by cases h) hH hs.bands.ta
  have hkd := k.cross_linear d (fun h => by cases h) hH hs.bands.td
  have h := (ht.stationaryCross hH hh hB hz hy).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left had (by positivity))
      (mul_le_mul_of_nonneg_left hka (by positivity)))
      (mul_le_mul_of_nonneg_left hkd (by positivity)))
  have hrem := mul_le_mul_of_nonneg_right hsmall (k.nonneg_total (right_mem_Icc.mpr hH))
  linarith only [h,hrem]

end Glass
