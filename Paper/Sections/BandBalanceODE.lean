import Paper.Sections.SignedMass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! §8.4. Project the ODE solution before taking positive parts. This
recovers the integrated balance and its terminal value even for a label
whose physical mass has vanished. -/
open Set MeasureTheory Filter
namespace Glass.TrialBand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} {j : SpeedBand} {H : ℝ} {u f : ℝ → E}

theorem ode_projection (hH : 0 ≤ H) (B : E →L[ℝ] ℝ)
    (hu : AbsolutelyContinuousOnInterval u 0 H)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 H), HasDerivAt u (f t) t)
    {r : ℝ → ℝ} (hr : ∀ᵐ t ∂volume.restrict (Icc 0 H), B (f t) = r t) :
    IntegrableOn r (Icc 0 H) ∧
      ∀ t ∈ Icc 0 H, B (u t) = B (u 0) + ∫ s in Icc 0 t, r s := by
  have ha := B.lipschitzWith.comp_absolutelyContinuousOnInterval hu
  have he : deriv (B ∘ u) =ᵐ[volume.restrict (Icc 0 H)] r := by
    filter_upwards [hd,hr] with t ht h
    exact (B.hasFDerivAt.comp_hasDerivAt t ht).deriv.trans h
  refine ⟨((intervalIntegrable_iff_integrableOn_Icc_of_le hH).mp
    ha.intervalIntegrable_deriv).congr_fun_ae he,?_⟩
  intro t ht
  have ht' : uIcc 0 t ⊆ uIcc 0 H := by
    rw [uIcc_of_le ht.1,uIcc_of_le hH]
    exact Icc_subset_Icc_right ht.2
  have he' : deriv (B ∘ u) =ᵐ[volume.restrict (Icc 0 t)] r :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) he
  rw [← integral_congr_ae he',integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht.1,(ha.mono ht').integral_deriv_eq_sub,
    Function.comp_apply,Function.comp_apply,add_sub_cancel]

theorem balances_of_ode (F : TrialBand ι j H) (hH : 0 ≤ H) (B : ι → E →L[ℝ] ℝ)
    (hu : AbsolutelyContinuousOnInterval u 0 H)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 H), HasDerivAt u (f t) t)
    {r : ι → ℝ → ℝ} (hr : ∀ i, ∀ᵐ t ∂volume.restrict (Icc 0 H), B i (f t) = r i t)
    (h₀ : ∀ i, 0 ≤ B i (u 0))
    (hm : ∀ i, ∀ t ∈ Icc 0 H, F.m i t = max (B i (u t)) 0) :
    F.Balances r ∧ ∀ i, ∀ t ∈ Icc 0 H, F.signedMass r i t = B i (u t) := by
  have hp (i) := ode_projection hH (B i) hu hd (hr i)
  have hs (i) : F.m i 0 = B i (u 0) := (hm i 0 (left_mem_Icc.mpr hH)).trans
    (max_eq_left (h₀ i))
  refine ⟨⟨fun i => (hp i).1,?_⟩,?_⟩
  · intro i t ht
    rw [hm i t ht,hs i,(hp i).2 t ht]
  · intro i t ht
    rw [signedMass,hs i,intervalIntegral.integral_of_le ht.1,
      ← integral_Icc_eq_integral_Ioc,(hp i).2 t ht]

variable {Ω : Type*} [TopologicalSpace Ω]

theorem balances_family (F : Ω → TrialBand ι j H) (hH : 0 ≤ H) (B : ι → E →L[ℝ] ℝ)
    {U V : Ω → ℝ → E} {R : Ω → ι → ℝ → ℝ}
    (hc : ContinuousOn (fun p : Ω × ℝ => U p.1 p.2) (univ ×ˢ Icc 0 H))
    (hu : ∀ z, AbsolutelyContinuousOnInterval (U z) 0 H)
    (hd : ∀ z, ∀ᵐ t ∂volume.restrict (Icc 0 H), HasDerivAt (U z) (V z t) t)
    (hr : ∀ z i, ∀ᵐ t ∂volume.restrict (Icc 0 H), B i (V z t) = R z i t)
    (h₀ : ∀ z i, 0 ≤ B i (U z 0))
    (hm : ∀ z i, ∀ t ∈ Icc 0 H, (F z).m i t = max (B i (U z t)) 0) :
    (∀ z, (F z).Balances (R z)) ∧
    (∀ i, ContinuousOn (fun p : Ω × ℝ => (F p.1).m i p.2) (univ ×ˢ Icc 0 H)) ∧
    (∀ i, ContinuousOn (fun p : Ω × ℝ => (F p.1).signedMass (R p.1) i p.2)
      (univ ×ˢ Icc 0 H)) ∧
    ∀ i, Continuous (fun z => (F z).signedMass (R z) i H) := by
  have h (z) := (F z).balances_of_ode hH B (hu z) (hd z) (hr z) (h₀ z) (hm z)
  have hb (i) : ContinuousOn (fun p : Ω × ℝ => B i (U p.1 p.2)) (univ ×ˢ Icc 0 H) :=
    (B i).continuous.comp_continuousOn hc
  have hs (i) : ContinuousOn (fun p : Ω × ℝ => (F p.1).signedMass (R p.1) i p.2)
      (univ ×ˢ Icc 0 H) :=
    (hb i).congr fun p hp => (h p.1).2 i p.2 hp.2
  refine ⟨fun z => (h z).1,?_,hs,?_⟩
  · intro i
    have hc' : ContinuousOn (fun p : Ω × ℝ => max (B i (U p.1 p.2)) 0)
        (univ ×ˢ Icc 0 H) :=
      continuous_max.comp_continuousOn ((hb i).prodMk continuousOn_const)
    exact hc'.congr fun p hp => hm p.1 i p.2 hp.2
  · intro i
    exact (hs i).comp_continuous (f := fun z => (z,H)) (continuous_id.prodMk continuous_const)
      (fun _ => ⟨mem_univ _,right_mem_Icc.mpr hH⟩)

end Glass.TrialBand
