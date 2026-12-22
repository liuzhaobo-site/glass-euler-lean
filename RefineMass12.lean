import Window12

/-! Keep the first-family running mass in every transverse interaction.
Compensators are initialized from a backward integral and are charged
to the same rate bound. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ} {p : State}

private theorem selected_rate {ι : Type} [Fintype ι]
    (u : Spend F.a F.d F.k F.P h B)
    (e : ι → Labels (Fin L) κ ν) (he : Function.Injective e)
    (hi : ∀ i, IntegrableOn (spaceRate F.P (e i)) (Icc 0 H)) :
    (∑ i, ∫ t in Icc 0 H, |spaceRate F.P (e i) t|) ≤ ∫ t in Icc 0 H, rateTotal F.P t := by
  rw [← integral_finsetSum _ (fun i _ => (hi i).abs)]
  refine integral_mono_ae (integrable_finsetSum _ (fun i _ => (hi i).abs))
    u.rateTotal_integrable (Eventually.of_forall fun t => ?_)
  unfold rateTotal
  apply Finset.sum_le_sum_of_injOn e he.injOn (Finset.subset_univ _)
  · intro i _
    simpa only [spaceRate,Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x => (F.P t x).rate (e i)) (μ := volume)
  exact fun _ _ _ => integral_nonneg (fun _ => abs_nonneg _)

private theorem rate_linear
    (u : Spend F.a F.d F.k F.P h B) (q : TrialBand.BandBounds F.a F.d F.k V)
    (hh : 0 < h) (hB : 0 ≤ B) (hV : 0 < V) (hH : 0 ≤ H) :
    (∫ t in Icc 0 H, rateTotal F.P t) ≤
      8 * spendCoeff h B * V * (F.a.total H + F.k.total H) := by
  have iad := F.a.overlap_integrable F.d
  have iak := F.a.overlap_integrable F.k
  have ikd := F.k.overlap_integrable F.d
  have he := integral_mono_ae u.rateTotal_integrable
    (((iad.add iak).add ikd).const_mul (spendCoeff h B)) (u.rateTotal_le hh hB)
  rw [integral_const_mul,integral_add' (iad.add iak) ikd,integral_add' iad iak] at he
  have hs : 0 ≤ spendCoeff h B := by unfold spendCoeff; positivity
  have h₁ := F.a.cross_linear F.d (fun h => by cases h) hH q.td
  have h₂ := F.a.cross_linear F.k (fun h => by cases h) hH q.tk
  have h₃ := F.k.cross_linear F.d (fun h => by cases h) hH q.td
  have h₄ := mul_nonneg (mul_nonneg hs hV.le) (F.k.nonneg_total (right_mem_Icc.mpr hH))
  refine (he.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) hs)).trans ?_
  linarith only [h₄]

set_option maxHeartbeats 400000 in
theorem refined_acoustic {J : Finset (Fin L)} (u : Spend F.a F.d F.k F.P h B)
    (q : TrialBand.BandBounds F.a F.d F.k V)
    (hh : 0 < h) (hB : 0 ≤ B) (hV : 0 < V) (hH : 0 ≤ H)
    (hs : 24 * spendCoeff h B * V ≤ 1/2)
    (hz : ∀ i, F.k.m i 0 = 0)
    (hb : ∀ l ∈ J, F.a.m l 0 = max (-(∫ s in (0:ℝ)..H, spaceRate F.P (la l) s)) 0) :
    F.a.total H + F.k.total H ≤ 2 * ∑ l ∈ Jᶜ, F.a.m l 0 := by
  have ht : H ∈ Icc (0:ℝ) H := right_mem_Icc.mpr hH
  have ha := selected_rate (F := F) u la
    (fun _ _ h => Sum.inl.inj (Sum.inl.inj h)) u.ba.1
  have hk := selected_rate (F := F) u lk (fun _ _ h => Sum.inr.inj h) u.bk.1
  have hJ : (∑ l ∈ J, F.a.m l 0) ≤ ∫ t in Icc 0 H, rateTotal F.P t := by
    refine le_trans (Finset.sum_le_sum fun l hl => ?_)
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
        (fun _ _ _ => integral_nonneg fun _ => abs_nonneg _)).trans ha)
    rw [hb l hl,intervalIntegral.integral_of_le hH,integral_Icc_eq_integral_Ioc]
    exact max_le ((neg_le_abs _).trans (by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun t => spaceRate F.P (la l) t) (μ := volume.restrict (Ioc 0 H))))
      (integral_nonneg fun _ => abs_nonneg _)
  have he : F.a.total 0 = (∑ l ∈ J, F.a.m l 0) + ∑ l ∈ Jᶜ, F.a.m l 0 := by
    rw [Finset.sum_add_sum_compl]
    simp [TrialBand.total,runningMass]
  have h₀ : F.k.total 0 = 0 := by simp [TrialBand.total,runningMass,hz]
  have hf := (F.a.balance_total u.ba ht).trans (add_le_add le_rfl ha)
  have hg := (F.k.balance_total u.bk ht).trans (add_le_add le_rfl hk)
  rw [he] at hf
  rw [h₀] at hg
  have hsum := mul_le_mul_of_nonneg_right hs
    (add_nonneg (F.a.nonneg_total ht) (F.k.nonneg_total ht))
  linarith only [hf,hg,hJ,hsum,rate_linear (F := F) u q hh hB hV hH]

variable (f : FiniteRun γ V T F H₀ φ r S y) (b : LaunchRows γ T F H₀ S τ)

set_option maxHeartbeats 700000 in
include f b in
theorem stationary_refined (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hH : 0 ≤ H) (hT : 0 < T) (hv : V ∈ Ioc (0:ℝ) (1/4))
    (hsmall : 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T * V < 1)
    (habs : 288*T*V ≤ 1/2) (hcontrol : UniformColumns γ H V (reference γ)) :
    F.k.total H ≤ 8*contactCoeff γ T*V^3*F.a.total H := by
  obtain ⟨hu,hb,htot⟩ := f.bounds hH hv.1 hT hsmall
  let C := contactCoeff γ T
  have hC : 0 < C := contactCoeff_pos hg hT
  have hh : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  have hsys := f.motion.preliminary (right_mem_Icc.mpr hH) hv.1 htot
  have h₁ := (F.a.overlap_integrable F.d).const_mul (C*V^2)
  have h₂ := (F.k.overlap_integrable F.a).const_mul (36*T)
  have h₃ := (F.k.overlap_integrable F.d).const_mul (36*T)
  have hi : ∀ᵐ t ∂volume.restrict (Icc 0 H), (∑ v, |spaceRate F.P (lk v) t|) ≤
      C*V^2 * F.a.overlap F.d t + 36*T * F.k.overlap F.a t + 36*T * F.k.overlap F.d t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,b.weights,hu.rate_slices,
      (F.a.band_product_integrable F.d).prod_right_ae,
      (F.k.band_product_integrable F.a).prod_right_ae,
      (F.k.band_product_integrable F.d).prod_right_ae] with t ht hr hir iad ika ikd
    have hmt := (bandsMass_mono F.a F.d F.k ht (right_mem_Icc.mpr hH) ht.2).trans htot
    obtain ⟨hcol,_⟩ := hcontrol (right_mem_Icc.mpr hH) hsys t ht
    have ha := iad.const_mul (C*V^2)
    have hd := ika.const_mul (36*T)
    have hk := ikd.const_mul (36*T)
    refine (TrialBand.space_abs_sum (f := fun v x => (F.P t x).rate (lk v))
      (fun v => hir (lk v))).trans ?_
    have h := integral_mono_ae
      (integrable_finsetSum Finset.univ (fun v _ => (hir (lk v)).abs))
      ((ha.add hd).add hk) (by
        filter_upwards [hr] with x hx
        obtain ⟨Q,_,_,_,he,hj,hcnd,hbr⟩ := hx
        simp only [he]
        exact stationary_bound hj hh hT.le (F.a.density_pos ht x) (F.d.density_pos ht x)
          (F.k.density_pos ht x) (C := C*V^2) (fun l i =>
            (ad_contact hg hc hT ht ⟨hv.1.le,hv.2⟩ hmt f.motion hcol hj
              (fun h => (hcnd h).no_principal) hbr l i).2))
    rw [integral_add' (ha.add hd) hk,integral_add' ha hd,integral_const_mul,
      integral_const_mul,integral_const_mul] at h
    exact h
  have h := integral_mono_ae
    (integrable_finsetSum Finset.univ (fun v _ => (f.bk.1 v).abs)) ((h₁.add h₂).add h₃) hi
  rw [integral_finsetSum _ (fun v _ => (f.bk.1 v).abs),
    integral_add' (h₁.add h₂) h₃,integral_add' h₁ h₂,integral_const_mul,
    integral_const_mul,integral_const_mul] at h
  have h0 : F.k.total 0 = 0 := by
    simp [TrialBand.total,runningMass,fun v => (f.plan.stationary v).1]
  have hk := F.k.balance_total f.bk (right_mem_Icc.mpr hH)
  rw [h0,zero_add] at hk
  have hu' := ((hk.trans h).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (F.a.cross_linear F.d (fun h => by cases h) hH hb.td) (by positivity : 0 ≤ C*V^2))
      (mul_le_mul_of_nonneg_left (F.k.cross_linear F.a (fun h => by cases h) hH hb.ta)
        (by positivity : 0 ≤ 36*T))) (mul_le_mul_of_nonneg_left
        (F.k.cross_linear F.d (fun h => by cases h) hH hb.td) (by positivity : 0 ≤ 36*T))))
  have hrem := mul_le_mul_of_nonneg_right habs (F.k.nonneg_total (right_mem_Icc.mpr hH))
  change F.k.total H ≤ 8*C*V^3*F.a.total H
  linarith only [hu',hrem]


include f b in
theorem contact_sextic {J : Finset (Fin L)} {d σ : ℝ}
    (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hH : 0 ≤ H) (hT : 0 < T) (hv : V ∈ Ioc (0:ℝ) (1/4))
    (hsmall : 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T * V ≤ 1/2)
    (habs : 288*T*V ≤ 1/2) (hcontrol : UniformColumns γ H V (reference γ))
    (hb : ∀ l ∈ J, F.a.m l 0 = max (-(∫ s in (0:ℝ)..H, spaceRate F.P (la l) s)) 0)
    (hseed : (∑ l ∈ Jᶜ, F.a.m l 0) ≤ 2*4^8*(σ*d^3)) (hd : V = 4*d) :
    (∑ i, F.k.m (r i) H) ≤ (8*contactCoeff γ T*4^3*4*4^8*σ)*d^6 := by
  have hsm := hsmall.trans_lt (show (1:ℝ)/2 < 1 by norm_num)
  obtain ⟨u,q,_⟩ := f.bounds hH hv.1 hT hsm
  have ha := refined_acoustic (F := F) u q (exp_pos _) hT.le hv.1 hH hsmall
    (fun i => (f.plan.stationary i).1) hb
  have ht : H ∈ Icc (0:ℝ) H := right_mem_Icc.mpr hH
  have hae : F.a.total H ≤ 4*4^8*(σ*d^3) := by
    linarith only [ha,hseed,F.k.nonneg_total ht]
  have hx : (∑ i, F.k.m (r i) H) ≤ F.k.total H := by
    rw [Equiv.sum_comp r (fun j => F.k.m j H)]
    exact Finset.sum_le_sum fun i _ => (F.k.running ht i).2 H ht
  have hv' := hv.1
  have hC := contactCoeff_pos hg hT
  exact (hx.trans (stationary_refined f b hg hc hH hT hv hsm habs hcontrol)).trans
    ((mul_le_mul_of_nonneg_left hae (by positivity)).trans_eq (by rw [hd]; ring))

end Glass.Reverse12.Weighted
