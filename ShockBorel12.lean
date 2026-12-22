import BorelTraces12

/-! A single measurable gain on the plane agrees, for almost every
time, at every spatial point, including all discontinuities. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace Glass.JumpSign12
open New12
variable {γ L T ρ : ℝ} {p : State} {U : Path}

theorem gain_borel (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (ha : Admissible γ L T U) :
    ∃ F : ℝ × ℝ → ℝ, Measurable F ∧ ∀ᵐ t ∂dx T, ∀ x,
      F (t,x) = jumpGain γ L (U t) x := by
  obtain ⟨A,B,hA,hB,hAB⟩ := borel_traces hL hb.1
  let F := fun z => ‖flux γ (B z) - flux γ (A z)‖ / ‖B z - A z‖ *
    |entropy γ (B z) - entropy γ (A z)|
  have hF : Measurable F :=
    ((((flux_measurable γ).comp hB).sub ((flux_measurable γ).comp hA)).norm.div
      (hB.sub hA).norm).mul
      (continuous_abs.measurable.comp (((entropy_measurable γ).comp hB).sub ((entropy_measurable γ).comp hA)))
  have hs : MeasurableSet (strip L T) := measurableSet_Ioo.prod measurableSet_Ioo
  refine ⟨(strip L T).indicator F,hF.indicator hs,?_⟩
  have hl := conservation_timeLip hg hL hT hr hk hb ha.1 ha.2.2.1
  filter_upwards [ae_restrict_of_ae (slice_tangents_ae hl),
    atom_support hg hL hT hr hk hb ha,ae_restrict_mem measurableSet_Ioo] with t ht hp he
  intro x
  by_cases hx : x ∈ Ioo 0 L
  · rw [Set.indicator_of_mem (show (t,x) ∈ strip L T from ⟨he,hx⟩)]
    have hnear := hb.2 t (Ioo_subset_Icc_self he)
    obtain ⟨g,heq,tr⟩ := near_traces hr hnear
    obtain ⟨u,hu,v,hv,htr⟩ := tr x hx
    have htrace := htr.trace hx heq
    obtain ⟨ha',hb'⟩ := hAB _ he _ hx u v htrace
    unfold F
    rw [ha',hb']
    by_cases hn : u = v
    · subst hn
      rw [jumpGain_eq (s:=0) hg hr hk hnear (by simp) hx hu hv htrace]
      simp
    obtain ⟨s,hs⟩ := ht he x u v hn htrace
    have htan := hs.tangent ha.1 hb he hx
    have hRH := (tangent_liu hg ha hb ⟨he,hx⟩ (hk hu) (hk hv) hn htan).1
    have hs' := jumpGain_eq hg hr hk hnear hRH hx hu hv htrace
    have hz : ‖v-u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))
    rw [← hRH,norm_smul,mul_div_cancel_right₀ _ hz,Real.norm_eq_abs,
      ← abs_neg s,← abs_mul,← hs',abs_of_nonneg (hp x).1]
  · have hn : (t,x) ∉ strip L T := fun h => hx h.2
    simp [Set.indicator_of_notMem hn,jumpGain,hx]

theorem shock_borel (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (ha : Admissible γ L T U) :
    ∃ A : Set (ℝ × ℝ), MeasurableSet A ∧ ∀ᵐ t ∂dx T, ∀ x : ℝ,
      (t,x) ∈ A ↔ jumpGain γ L (U t) x ≠ 0 := by
  obtain ⟨F,hF,h⟩ := gain_borel hg hL hT hr hk hb ha
  refine ⟨{z | F z ≠ 0},(hF (measurableSet_singleton (0:ℝ))).compl,?_⟩
  filter_upwards [h] with t ht
  intro x
  rw [ht]

end Glass.JumpSign12
