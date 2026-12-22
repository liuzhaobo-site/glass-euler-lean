import Paper.Sections.Motion

/-! Positivity of the signed balances in (7.6). The shape rate is taken
before clipping, and the source inequality is imposed almost everywhere.
A possibly charged acoustic label is excluded from the conclusion. -/
open Set MeasureTheory Filter
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {H V h B K : ℝ} {i j j' : SpeedBand}

omit [Fintype ν] in
theorem leaf_signed_nonneg (U : TrialBand ν i H) (F : TrialBand ι j H)
    (G : TrialBand κ j' H) (hij : i ≠ j) (hij' : i ≠ j')
    (hK : 0 ≤ K) (hf : F.total H ≤ 2*V) (hg : G.total H ≤ 2*V)
    (l : ν) {M : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (ha : AbsolutelyContinuousOnInterval M 0 H)
    (h₀ : 0 ≤ M 0) (hm : AEStronglyMeasurable (fun t => ∫ x, u t x) (volume.restrict (Icc 0 H)))
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x,
      |u s x| ≤ K * (max (M s) 0 * U.φ l (x-U.X l s)) *
        (bandDensity F.X F.m F.φ s x + bandDensity G.X G.m G.φ s x))
    (hd : ∀ᵐ s ∂volume.restrict (Icc 0 H), (∫ x, u s x) ≤ deriv M s)
    {t : ℝ} (ht : t ∈ Icc 0 H) : 0 ≤ M t := by
  have hH := ht.1.trans ht.2
  have hc := ha.continuousOn
  rw [uIcc_of_le hH] at hc
  obtain ⟨hr,he⟩ := leaf_time_rate F G hij hij' hH hK (U.lip l) (U.speed l)
    (U.shape l) (U.compact l) (U.nonneg l) (U.prob l) hf hg hc hm hb
  have hsub : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
  have hac := ha.mono (show uIcc 0 t ⊆ uIcc 0 H by
    rwa [uIcc_of_le ht.1,uIcc_of_le hH])
  apply balance_nonneg ht.1 hac (rate_on_subinterval le_rfl ht.1 ht.2 hr).1 h₀
  exact ae_restrict_of_ae_restrict_of_subset hsub
    ((he.and hd).mono fun _ h => h.1.symm.trans_le h.2)

omit [Fintype ν] in
theorem InputBalance.nonnegative {U : TrialBand ν i H} {F : TrialBand ι j H}
    {G : TrialBand κ j' H} {l : ν} {M b c : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hm : InputBalance U F G h B l M b c u)
    (hij : i ≠ j) (hij' : i ≠ j') (hh : 0 < h) (hB : 0 ≤ B)
    (hf : F.total H ≤ 2*V) (hg : G.total H ≤ 2*V)
    (hc : c =ᵐ[volume.restrict (Icc 0 H)] 0) {t : ℝ} (ht : t ∈ Icc 0 H) : 0 ≤ M t := by
  refine leaf_signed_nonneg U F G hij hij' (by positivity : 0 ≤ 2*B/h) hf hg l
    hm.ac hm.init hm.meas (LeafShares.bound F G hh hB (U.nonneg l) hm.split) ?_ ht
  filter_upwards [hm.law,hm.positive,hc] with s he hn hz
  rw [he,hz,Pi.zero_apply,sub_zero]
  exact le_add_of_nonneg_right hn.1

variable {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

theorem BookTrial.nonnegative (ht : BookTrial a d k P h B) (hw : StationaryMeasurable P H)
    (hs : TrialBand.BandBounds a d k V) (hH : 0 ≤ H) (hh : 0 < h) (hB : 0 ≤ B)
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i, 0 ≤ (P t x).yad l i) :
    ∀ t ∈ Icc 0 H, (∀ l, (∀ᵐ y ∂volume.restrict (Icc 0 H), ∀ᵐ x, (P y x).charge l = 0) →
      0 ≤ a.signedMass (spaceRate P ∘ la) l t) ∧
      (∀ i, 0 ≤ d.signedMass (spaceRate P ∘ ld) i t) ∧
      ∀ r, 0 ≤ k.signedMass (spaceRate P ∘ lk) r t := by
  intro t ht'
  refine ⟨fun l hl => ?_,fun i => ?_,fun r => ?_⟩
  · refine (ht.debitBalance hH l).nonnegative (fun h => by cases h) (fun h => by cases h)
      hh hB hs.td hs.tk ?_ ht'
    filter_upwards [hl,ae_restrict_mem measurableSet_Icc] with y hy hy'
    rw [debit,indicator_of_mem hy',Pi.zero_apply]
    exact integral_eq_zero_of_ae hy
  · exact (ht.creditBalance hH i).nonnegative (fun h => by cases h) (fun h => by cases h)
      hh hB hs.ta hs.tk EventuallyEq.rfl ht'
  · obtain ⟨hu,_⟩ := ht.drift_split hh hB r (hw r)
    obtain ⟨hac,h₀,hm,hd⟩ := k.signed_balance ht.bk hH r
    refine leaf_signed_nonneg k a d (fun h => by cases h) (fun h => by cases h)
      (by positivity : 0 ≤ 36*B) hs.ta hs.td r (u := fun s x => (P s x).driftK r)
      hac h₀ hu.integral_prod_left.aestronglyMeasurable ?_ ?_ ht'
    · filter_upwards [ht.rows,ae_restrict_mem measurableSet_Icc] with s hr hm'
      filter_upwards [hr] with x hx
      obtain ⟨_,_,_,_,hrow⟩ := hx
      rw [← hm s hm']
      exact hrow.driftK_bound hh hB (a.density_pos hm' x) (d.density_pos hm' x)
        (k.density_pos hm' x) r
    · filter_upwards [hd,hu.prod_right_ae,(ht.rate (lk r)).prod_right_ae,hy] with s he hi hj hp
      rw [he]
      apply integral_mono_ae hi hj
      filter_upwards [hp] with x hx
      rw [CrossingBook.rate_stationary]
      exact le_add_of_nonneg_right ((P s x).source_pos hx r)

end Glass
