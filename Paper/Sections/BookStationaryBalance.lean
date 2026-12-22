import Paper.Sections.AllocationTrial
import Paper.Sections.StationaryAmount

/-! §9.2. The stationary mass is the actual untruncated signed balance,
so the source and coefficient recovered from the rows give the ODE
needed for the designated birth lower bound. -/
open Set MeasureTheory Filter
open scoped Topology
namespace Glass

theorem StationaryBalance.mono {K K' H : ℝ} {m R b : ℝ → ℝ}
    (hm : StationaryBalance K H m R b) (h : K ≤ K') : StationaryBalance K' H m R b :=
  ⟨hm.mass,hm.start,hm.rate,hm.births,hm.sign,hm.ode,hm.bound.trans h⟩

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H V h B : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

theorem BookTrial.stationary_balance (ht : BookTrial a d k P h B)
    (hw : StationaryMeasurable P H) (hs : TrialBand.BandBounds a d k V)
    (hH : 0 ≤ H) (hh : 0 < h) (hB : 0 ≤ B)
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i, 0 ≤ (P t x).yad l i) (r : ν) :
    StationaryBalance (8*(36*B)*V) H (k.m r) (stationaryExponent k P r)
      (stationaryBirth P r) := by
  let M := k.signedMass (spaceRate P ∘ lk) r
  obtain ⟨hac,_,hm,hd⟩ := k.signed_balance ht.bk hH r
  have he : EqOn (k.m r) M (Icc 0 H) := fun t ht' =>
    (hm t ht').trans (max_eq_left ((ht.nonnegative hw hs hH hh hB hy t ht').2.2 r))
  obtain ⟨hu,hb⟩ := ht.drift_split hh hB r (hw r)
  have hc := hac.continuousOn
  rw [uIcc_of_le hH] at hc
  obtain ⟨hr,hg⟩ := leaf_time_rate a d (i := .k) (m := M)
    (u := fun t x => (P t x).driftK r) (fun h => by cases h) (fun h => by cases h)
    hH (by positivity : 0 ≤ 36*B) (k.lip r) (k.speed r)
    (k.shape r) (k.compact r) (k.nonneg r) (k.prob r) hs.ta hs.td hc
    hu.integral_prod_left.aestronglyMeasurable (by
      filter_upwards [ht.rows,ae_restrict_mem measurableSet_Icc] with t hrow ht'
      filter_upwards [hrow] with x hx
      obtain ⟨_,_,_,_,hrule⟩ := hx
      unfold M
      rw [← hm t ht']
      exact hrule.driftK_bound hh hB (a.density_pos ht' x) (d.density_pos ht' x)
        (k.density_pos ht' x) r)
  obtain ⟨hi,hl⟩ := rate_on_subinterval le_rfl hH le_rfl hr
  refine ⟨hac.congr (by rw [uIcc_of_le hH]; exact he.symm),
    k.pos r 0 (left_mem_Icc.mpr hH),hi,
    (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mpr hb.integral_prod_left,?_,?_,hl⟩
  · filter_upwards [hy] with t ht'
    exact integral_nonneg_of_ae (ht'.mono fun x hx => (P t x).source_pos hx r)
  · have hmem : ∀ᵐ t ∂volume.restrict (Icc 0 H), t ∈ Ioo 0 H := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hmem,hd,hg,hu.prod_right_ae,hb.prod_right_ae] with t ht' hdt hgt hui hbi
    have he' : k.m r =ᶠ[𝓝 t] M := by
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs'
      exact he (Ioo_subset_Icc_self hs')
    rw [he'.deriv_eq,show deriv M t = spaceRate P (lk r) t from hdt,
      hm t (Ioo_subset_Icc_self ht'),
      show stationaryExponent k P r t * max (k.signedMass (spaceRate P ∘ lk) r t) 0 =
        ∫ x, (P t x).driftK r from hgt.symm]
    unfold stationaryBirth
    rw [← integral_add hui hbi]
    exact integral_congr_ae (Eventually.of_forall fun x => (P t x).rate_stationary r)

theorem BookTrial.stationary_balance_of_le (ht : BookTrial a d k P h B)
    (hw : StationaryMeasurable P H) (hs : TrialBand.BandBounds a d k V)
    (hH : 0 ≤ H) (hh : 0 < h) (hB : 0 ≤ B)
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i, 0 ≤ (P t x).yad l i)
    {K : ℝ} (hK : 8*(36*B)*V ≤ K) (r : ν) :
    StationaryBalance K H (k.m r) (stationaryExponent k P r) (stationaryBirth P r) :=
  (ht.stationary_balance hw hs hH hh hB hy r).mono hK

end Glass
