import Paper.Sections.GapTranslate

/-! §8.3. A strictly positive gap cannot close. The differential
inequality need only hold while the endpoints are in the original order. -/
open MeasureTheory Set Function
open scoped NNReal
namespace Glass

variable {Y d : ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {H V K : ℝ}

theorem gap_first (hH : 0 ≤ H) (hK : 0 ≤ K) (hV : 0 ≤ V) (hsmall : K*V ≤ 1/2)
    (ha : AbsolutelyContinuousOnInterval d 0 H) (h₀ : 0 < d 0)
    (hy : ContinuousOn Y (Icc 0 H)) (hq : ContinuousOn (uncurry Q) (Icc 0 H ×ˢ univ))
    (hn : ∀ u ∈ Icc 0 H, ∀ x, 0 ≤ Q u x)
    (htr : ∀ z ∈ Icc 0 (runningMass d H), (∫ u in Icc 0 H, Q u (Y u + z)) ≤ V)
    (hder : ∀ᵐ u ∂volume.restrict (Icc 0 H),
      0 ≤ d u → -K * (∫ z in (0:ℝ)..d u, Q u (Y u+z)) ≤ deriv d u) :
    ∀ t ∈ Icc 0 H, d 0/2 ≤ d t := by
  have hc := ha.continuousOn
  rw [uIcc_of_le hH] at hc
  have pre (b : ℝ) (hb : b ∈ Icc 0 H) (hd : ∀ u ∈ Icc 0 b, 0 ≤ d u) :
      ∀ t ∈ Icc 0 b, d 0/2 ≤ d t := by
    have sub : Icc (0:ℝ) b ⊆ Icc 0 H := Icc_subset_Icc_right hb.2
    have sub' : uIcc (0:ℝ) b ⊆ uIcc 0 H := by
      rwa [uIcc_of_le hb.1, uIcc_of_le hH]
    have hmax : runningMass d b ≤ runningMass d H := by
      obtain ⟨x,hx,he,_⟩ := runningMass_attains hc hb
      obtain ⟨_,_,he',hall⟩ := runningMass_attains hc (right_mem_Icc.mpr hH)
      rw [he,he']
      exact hall x (sub hx)
    refine gap_persistence (Y := Y) (Q := Q) hb.1 hK hV hsmall (ha.mono sub') hd
      (hy.mono sub) (hq.mono (fun _ h => ⟨sub h.1,h.2⟩))
      (fun u hu => hn u (sub hu)) ?_ ?_
    · intro z hz
      have hqz : ContinuousOn (fun u => Q u (Y u+z)) (Icc 0 H) :=
        hq.comp (f := fun u => (u,Y u+z)) (continuousOn_id.prodMk (hy.add continuousOn_const))
          (fun _ hu => ⟨hu,mem_univ _⟩)
      refine (setIntegral_mono_set hqz.integrableOn_Icc ?_ sub.eventuallySubset).trans
        (htr z (Icc_subset_Icc_right hmax hz))
      exact ae_restrict_of_forall_mem measurableSet_Icc (fun u hu => hn u hu _)
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset sub hder,
        ae_restrict_mem measurableSet_Icc] with u hu hmem
      exact hu (hd u hmem)
  have zero (t : ℝ) (ht : t ∈ Icc 0 H) (ht' : d t ≤ 0) :
      ∃ x ∈ Icc 0 t, d x = 0 :=
    intermediate_value_Icc' ht.1 (hc.mono (Icc_subset_Icc_right ht.2))
      (show (0:ℝ) ∈ Icc (d t) (d 0) from ⟨ht',h₀.le⟩)
  apply pre H (right_mem_Icc.mpr hH)
  intro t ht
  by_contra! ht'
  obtain ⟨x,hx,hx'⟩ := zero t ht ht'.le
  have hclosed : IsClosed {u ∈ Icc (0:ℝ) H | d u = 0} :=
    isClosed_Icc.isClosed_eq hc continuousOn_const
  have hcomp := isCompact_Icc.of_isClosed_subset hclosed (fun _ hu => hu.1)
  obtain ⟨b,⟨hb,hbz⟩,hmin⟩ := hcomp.exists_isLeast
    ⟨x,Icc_subset_Icc_right ht.2 hx,hx'⟩
  have hd (u : ℝ) (hu : u ∈ Icc 0 b) : 0 ≤ d u := by
    by_contra! hu'
    have huH := Icc_subset_Icc_right hb.2 hu
    obtain ⟨v,hv,hvz⟩ := zero u huH hu'.le
    have hbu : b ≤ u := (hmin (show v ∈ {r ∈ Icc (0:ℝ) H | d r = 0} from
      ⟨Icc_subset_Icc_right huH.2 hv,hvz⟩)).trans hv.2
    exact hu'.ne ((le_antisymm hu.2 hbu) ▸ hbz)
  linarith only [h₀,hbz,pre b hb hd b (right_mem_Icc.mpr hb.1)]

variable {ι κ : Type} [Fintype ι] [Fintype κ] {i j j₂ : SpeedBand} {L : ℝ≥0}
    (F : TrialBand ι j H) (G : TrialBand κ j₂ H)

theorem gap_from_bands_first (hij : i ≠ j) (hik : i ≠ j₂) (hH : 0 ≤ H)
    (hK : 0 ≤ K) (hsmall : 8*K*V ≤ 1/2)
    (ha : AbsolutelyContinuousOnInterval d 0 H) (h₀ : 0 < d 0)
    (hy : LipschitzOnWith L Y (Icc 0 H)) (hs : InSpeedBand H i Y)
    (hf : F.total H ≤ 2*V) (hg : G.total H ≤ 2*V)
    (hder : ∀ᵐ t ∂volume.restrict (Icc 0 H),
      0 ≤ d t → -K * (∫ z in (0:ℝ)..d t, bandDensity F.X F.m F.φ t (Y t+z) +
        bandDensity G.X G.m G.φ t (Y t+z)) ≤ deriv d t) :
    ∀ t ∈ Icc 0 H, d 0/2 ≤ d t := by
  have hv : 0 ≤ V := by linarith only [hf,F.nonneg_total (right_mem_Icc.mpr hH)]
  exact gap_first
    (Q := fun t x => bandDensity F.X F.m F.φ t x + bandDensity G.X G.m G.φ t x)
    hH hK (by positivity : 0 ≤ 8*V) (by linarith only [hsmall]) ha h₀ hy.continuousOn
    (F.density_continuous.add G.density_continuous)
    (fun t ht x => add_nonneg (F.density_nonneg t ht x) (G.density_nonneg t ht x))
    (fun z _ => F.translate_pair G hij hik hH hy hs hf hg z) hder

end Glass

