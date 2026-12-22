import Paper.Sections.Interaction
import Paper.Sections.Bootstrap

/-! §8.3. Bound the loss of a nonnegative gap after its maximum.
The transverse estimate is needed only for shifts up to the largest gap. -/
open Set MeasureTheory Function
namespace Glass

variable {Y d : ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {H s t M V K : ℝ}

/-- The rectangle over [s,t] is tested against translates of the left edge.
The estimate is independent of the choice of time subinterval. -/
theorem gap_rectangle (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H) (hm : 0 ≤ M)
    (hy : ContinuousOn Y (Icc 0 H))
    (hq : ContinuousOn (uncurry Q) (Icc 0 H ×ˢ univ))
    (hn : ∀ u ∈ Icc 0 H, ∀ x, 0 ≤ Q u x)
    (htr : ∀ z ∈ Icc 0 M, (∫ u in Icc 0 H, Q u (Y u + z)) ≤ V) :
    IntervalIntegrable (fun u => ∫ z in Icc 0 M, Q u (Y u + z)) volume s t ∧
    (∫ u in s..t, ∫ z in Icc 0 M, Q u (Y u + z)) ≤ M*V := by
  let G := fun u z => Q u (Y u + z)
  have sub : Icc s t ⊆ Icc 0 H := Icc_subset_Icc hs ht
  have hint : Integrable (uncurry G) ((volume.restrict (Icc s t)).prod
      (volume.restrict (Icc 0 M))) := by
    rw [Measure.prod_restrict, ← IntegrableOn]
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    have hY := hy.comp (f := Prod.fst) continuousOn_fst
      (show MapsTo Prod.fst (Icc s t ×ˢ Icc 0 M) (Icc 0 H) from fun _ h => sub h.1)
    exact hq.comp (f := fun p : ℝ × ℝ => (p.1,Y p.1+p.2))
      (continuousOn_fst.prodMk (hY.add continuousOn_snd)) (fun _ h => ⟨sub h.1,mem_univ _⟩)
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hint.integral_prod_left,?_⟩
  rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc]
  change (∫ u in Icc s t, ∫ z in Icc 0 M, G u z) ≤ _
  rw [integral_integral_swap hint]
  have hz (z) (h : z ∈ Icc 0 M) : (∫ u in Icc s t, G u z) ≤ V := by
    have hc : ContinuousOn (fun u => G u z) (Icc 0 H) :=
      hq.comp (f := fun u => (u,Y u+z)) (continuousOn_id.prodMk (hy.add continuousOn_const))
        (fun _ hu => ⟨hu,mem_univ _⟩)
    refine (setIntegral_mono_set hc.integrableOn_Icc ?_ sub.eventuallySubset).trans (htr z h)
    exact ae_restrict_of_forall_mem measurableSet_Icc (fun u hu => hn u hu _)
  refine (setIntegral_mono_on hint.integral_prod_right (integrable_const V)
    measurableSet_Icc hz).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Icc_of_le hm, sub_zero, smul_eq_mul]

/-- The loss from the left endpoint is controlled by any upper bound M
on the gap over this interval, including an attained maximum. -/
theorem gap_loss (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H) (hK : 0 ≤ K)
    (ha : AbsolutelyContinuousOnInterval d 0 H) (hd : ∀ u ∈ Icc 0 H, 0 ≤ d u)
    (hy : ContinuousOn Y (Icc 0 H)) (hq : ContinuousOn (uncurry Q) (Icc 0 H ×ˢ univ))
    (hn : ∀ u ∈ Icc 0 H, ∀ x, 0 ≤ Q u x)
    (htr : ∀ z ∈ Icc 0 M, (∫ u in Icc 0 H, Q u (Y u + z)) ≤ V)
    (hmax : ∀ u ∈ Icc s t, d u ≤ M)
    (hder : ∀ᵐ u ∂volume.restrict (Icc 0 H),
      -K * (∫ z in (0:ℝ)..d u, Q u (Y u+z)) ≤ deriv d u) :
    d s - d t ≤ K*V*M := by
  have sub : Icc s t ⊆ Icc 0 H := Icc_subset_Icc hs ht
  have hsub : uIcc s t ⊆ uIcc 0 H := by
    rw [uIcc_of_le hst,uIcc_of_le (hs.trans (hst.trans ht))]
    exact sub
  have hm := (hd s (sub (left_mem_Icc.mpr hst))).trans (hmax s (left_mem_Icc.mpr hst))
  obtain ⟨hi,hb⟩ := gap_rectangle hs hst ht hm hy hq hn htr
  have hl : (fun u => -K * (∫ z in Icc 0 M, Q u (Y u+z))) ≤ᵐ[volume.restrict (Icc s t)]
      deriv d := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub hder,
      ae_restrict_mem measurableSet_Icc] with u hu hmem
    refine le_trans ?_ hu
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hK)
    rw [intervalIntegral.integral_of_le (hd u (sub hmem)), ← integral_Icc_eq_integral_Ioc]
    have hc : ContinuousOn (fun z => Q u (Y u+z)) (Icc 0 M) :=
      hq.comp (f := fun z => (u,Y u+z))
        (continuousOn_const.prodMk (continuousOn_const.add continuousOn_id))
        (fun _ _ => ⟨sub hmem,mem_univ _⟩)
    exact setIntegral_mono_set hc.integrableOn_Icc (ae_of_all _ fun _ => hn u (sub hmem) _)
      (Icc_subset_Icc_right (hmax u hmem)).eventuallySubset
  have hu := intervalIntegral.integral_mono_ae_restrict hst (hi.const_mul (-K))
    (ha.mono hsub).intervalIntegrable_deriv hl
  rw [intervalIntegral.integral_const_mul, (ha.mono hsub).integral_deriv_eq_sub] at hu
  linarith only [hu, mul_le_mul_of_nonneg_left hb hK]

/-- The current gap is at least half of its entire running maximum. -/
theorem gap_persistence_max (hH : 0 ≤ H) (hK : 0 ≤ K) (hsmall : K*V ≤ 1/2)
    (ha : AbsolutelyContinuousOnInterval d 0 H) (hd : ∀ u ∈ Icc 0 H, 0 ≤ d u)
    (hy : ContinuousOn Y (Icc 0 H)) (hq : ContinuousOn (uncurry Q) (Icc 0 H ×ˢ univ))
    (hn : ∀ u ∈ Icc 0 H, ∀ x, 0 ≤ Q u x)
    (htr : ∀ z ∈ Icc 0 (runningMass d H), (∫ u in Icc 0 H, Q u (Y u + z)) ≤ V)
    (hder : ∀ᵐ u ∂volume.restrict (Icc 0 H),
      -K * (∫ z in (0:ℝ)..d u, Q u (Y u+z)) ≤ deriv d u) :
    ∀ t ∈ Icc 0 H, ∀ s ∈ Icc 0 t, d s/2 ≤ d t := by
  have hc := ha.continuousOn
  rw [uIcc_of_le hH] at hc
  obtain ⟨b,_,he,hall⟩ := runningMass_attains hc (right_mem_Icc.mpr hH)
  intro t ht s hs
  obtain ⟨a,ha',_,hmax⟩ := runningMass_attains hc ht
  have ham : a ∈ Icc 0 H := Icc_subset_Icc_right ht.2 ha'
  have hl : d a ≤ runningMass d H := (hall a ham).trans_eq he.symm
  have h := gap_loss ha'.1 ha'.2 ht.2 hK ha hd hy hq hn
    (fun z hz => htr z (Icc_subset_Icc_right hl hz))
    (fun u hu => hmax u (Icc_subset_Icc_left ha'.1 hu)) hder
  linarith only [h, mul_le_mul_of_nonneg_right hsmall (hd a ham), hmax s hs]

theorem gap_persistence (hH : 0 ≤ H) (hK : 0 ≤ K) (_hV : 0 ≤ V) (hsmall : K*V ≤ 1/2)
    (ha : AbsolutelyContinuousOnInterval d 0 H) (hd : ∀ u ∈ Icc 0 H, 0 ≤ d u)
    (hy : ContinuousOn Y (Icc 0 H)) (hq : ContinuousOn (uncurry Q) (Icc 0 H ×ˢ univ))
    (hn : ∀ u ∈ Icc 0 H, ∀ x, 0 ≤ Q u x)
    (htr : ∀ z ∈ Icc 0 (runningMass d H), (∫ u in Icc 0 H, Q u (Y u + z)) ≤ V)
    (hder : ∀ᵐ u ∂volume.restrict (Icc 0 H),
      -K * (∫ z in (0:ℝ)..d u, Q u (Y u+z)) ≤ deriv d u) :
    ∀ t ∈ Icc 0 H, d 0/2 ≤ d t :=
  fun t ht => gap_persistence_max hH hK hsmall ha hd hy hq hn htr hder t ht 0
    (left_mem_Icc.mpr ht.1)

end Glass
