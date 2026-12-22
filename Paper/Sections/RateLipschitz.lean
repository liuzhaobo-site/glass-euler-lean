import Paper.Sections.EarlyDynamics
import Paper.Sections.RateIntegral
import Paper.Sections.MeanDrift

/-! Fixed precision space-integrated rates are essentially bounded in time.
The argument controls the truncated mass without requiring a mass fixed point. -/
open MeasureTheory Set
open scoped NNReal
namespace Glass
variable {ι κ ν : Type} {H h B : ℝ}

theorem TrialBand.balance_lipschitz {i : SpeedBand} (F : TrialBand ι i H)
    {r : ι → ℝ → ℝ} (hr : F.Balances r) (hH : 0 ≤ H) (l : ι)
    {C : ℝ≥0} (hc : ∀ᵐ u ∂volume.restrict (Icc 0 H), |r l u| ≤ C) :
    LipschitzOnWith C (F.m l) (Icc 0 H) := by
  obtain ⟨ha,_,he,hd⟩ := F.signed_balance hr hH l
  have hinc (s t : ℝ) (hs : s ∈ Icc 0 H) (ht : t ∈ Icc 0 H) (hst : s ≤ t) :
      |F.m l t - F.m l s| ≤ C*(t-s) := by
    have hsub : Icc s t ⊆ Icc 0 H := Icc_subset_Icc hs.1 ht.2
    have hmono : uIcc s t ⊆ uIcc 0 H := by rwa [uIcc_of_le hst,uIcc_of_le hH]
    rw [he s hs,he t ht]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [← Real.norm_eq_abs]
    apply ac_drift hst (ha.mono hmono)
    apply ae_restrict_of_ae_restrict_of_subset hsub
    filter_upwards [hd,hc] with t ht' h
    rwa [ht',Real.norm_eq_abs]
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht s hs
  rcases le_total s t with h|h
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hinc s t hs ht h
  · rw [dist_comm,dist_comm t s,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hinc t s ht hs h

variable [Fintype ι] [Fintype κ] [Fintype ν]
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

theorem TrialBand.overlap_bounded {i j : SpeedBand} (F : TrialBand ι i H)
    (G : TrialBand κ j H) :
    ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 H), F.overlap G t ≤ C := by
  obtain ⟨A,hA,hf⟩ := F.label_bound
  refine ⟨A*G.total H,?_⟩
  filter_upwards [(F.band_product_integrable G).prod_right_ae,
    ae_restrict_mem measurableSet_Icc] with t hi ht
  have hq := integrable_finsetSum Finset.univ fun l _ => (G.label_spec ht l).2.2
  have he := integral_mono hi (hq.const_mul A) (fun x =>
    mul_le_mul_of_nonneg_right (hf t ht x) (G.density_nonneg t ht x))
  rw [integral_const_mul,integral_finsetSum _ (fun l _ => (G.label_spec ht l).2.2)] at he
  exact he.trans (mul_le_mul_of_nonneg_left ((G.label_total ht).trans (G.before_total ht)) hA)

theorem BookTrial.rate_bound (ht : BookTrial a d k P h B) (hh : 0 < h) (hB : 0 ≤ B) :
    ∃ C : ℝ≥0, ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ e, |spaceRate P e t| ≤ C := by
  obtain ⟨A₁,ha⟩ := a.overlap_bounded d
  obtain ⟨A₂,hb⟩ := a.overlap_bounded k
  obtain ⟨A₃,hc⟩ := k.overlap_bounded d
  refine ⟨(spendCoeff h B * (A₁+A₂+A₃)).toNNReal,?_⟩
  filter_upwards [ht.rateTotal_le hh hB,ha,hb,hc] with t hr ha' hb' hc'
  intro e
  have hs : 0 ≤ spendCoeff h B := by unfold spendCoeff; positivity
  have he : |spaceRate P e t| ≤ ∫ x, |(P t x).rate e| := by
    simpa only [spaceRate,Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x => (P t x).rate e) (μ := volume)
  have hme : (∫ x, |(P t x).rate e|) ≤ rateTotal P t :=
    Finset.single_le_sum (f := fun i => ∫ x, |(P t x).rate i|)
      (fun _ _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ e)
  exact ((he.trans hme).trans hr).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add ha' hb') hc') hs).trans (Real.le_coe_toNNReal _))

theorem BookTrial.mass_lipschitz (ht : BookTrial a d k P h B)
    (hH : 0 ≤ H) (hh : 0 < h) (hB : 0 ≤ B) :
    ∃ C : ℝ≥0, (∀ l, LipschitzOnWith C (a.m l) (Icc 0 H)) ∧
      (∀ i, LipschitzOnWith C (d.m i) (Icc 0 H)) ∧
      ∀ r, LipschitzOnWith C (k.m r) (Icc 0 H) := by
  obtain ⟨C,hC⟩ := ht.rate_bound hh hB
  exact ⟨C,fun l => a.balance_lipschitz ht.ba hH l (hC.mono fun _ hu => hu (la l)),
    fun i => d.balance_lipschitz ht.bd hH i (hC.mono fun _ hu => hu (ld i)),
    fun r => k.balance_lipschitz ht.bk hH r (hC.mono fun _ hu => hu (lk r))⟩

end Glass
