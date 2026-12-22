import Paper.Sections.Free

/-! Attainment of the three local time infima in §3.2, conditional on
closedness under limits of trajectories with decreasing terminal times. -/

open Set MeasureTheory
namespace Glass

def ReachClosed (γ L : ℝ) (p : State) (ρ : ℝ) : Prop :=
  ∀ (f : Profile) (A : Set State), IsClosed A → ∀ T : ℝ, 0 < T →
    (∀ n : ℕ, ∃ q ∈ A, Reach γ L (T + 1 / ((n : ℝ) + 1)) p ρ f q) →
    ∃ q ∈ A, Reach γ L T p ρ f q

variable {γ L ρ : ℝ} {p : State}

/-- Apply the sequential closedness hypothesis separately to each datum.
Waiting reaches the same sequence of times for every datum. -/
theorem ReachClosed.at_inf (hc : ReachClosed γ L p ρ) (hg : 1 < γ) (hL : 0 < L)
    {s : Set ℝ} (hs : s.Nonempty) (hpos : 0 < sInf s)
    {f : Profile} {A : Set State} (hA : IsClosed A)
    (hf : ∀ t ∈ s, ∃ q ∈ A, Reach γ L t p ρ f q) :
    ∃ q ∈ A, Reach γ L (sInf s) p ρ f q := by
  apply hc f A hA (sInf s) hpos
  intro n
  obtain ⟨t,ht,hlt⟩ := exists_lt_of_csInf_lt hs
    (show sInf s < sInf s + 1 / ((n : ℝ) + 1) by
      exact lt_add_of_pos_right _ (by positivity))
  obtain ⟨q,hq,hr⟩ := hf t ht
  exact ⟨q,hq,reach_wait hg hL hr hlt.le⟩

private theorem positive_time_inf {s : Set ℝ} (hs : s.Nonempty)
    {b : ℝ} (hb : 0 < b) (hl : ∀ t ∈ s, b ≤ t) :
    0 < sInf s ∧ sInf s ∈ lowerBounds s :=
  ⟨hb.trans_le (le_csInf hs hl), fun _ ht => csInf_le ⟨b,fun _ h => hl _ h⟩ ht⟩

/-- For a nonempty pair problem the physicality and distance restrictions
at its initial constant follow from the first time slice. -/
theorem pair_initial_bound {u v : State} (hL : 0 < L) (hρ : 0 ≤ ρ)
    (hn : (PairTimes γ L p ρ u v).Nonempty) :
    Physical γ u ∧ ‖u-p‖ ≤ ρ := by
  obtain ⟨t,ht,_,U,hU,hb,hi,_⟩ := hn
  obtain ⟨K,_,hK,hval⟩ := hU.2.1
  have h₀ := left_mem_Icc.mpr ht.le
  have hm : volume (Ioo 0 L) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hL).ne'
  have hu : ∀ᵐ x ∂dx L, U 0 x = u := hi
  obtain ⟨x,_,hx,hk,hx'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm
    (hu.and ((hval 0 h₀).and (near_ae hρ (hb.2 0 h₀))))
  rw [hx] at hk hx'
  exact ⟨hK hk,hx'⟩

theorem minima_of_closed {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ r : ℝ, 0 < r ∧ ∀ L ρ δ : ℝ, 0 < L → 0 < ρ → ρ ≤ r → 0 < δ → δ ≤ r →
      ReachClosed γ L p ρ →
      ((FreeTimes γ L p ρ δ).Nonempty →
        IsLeast (FreeTimes γ L p ρ δ) (sInf (FreeTimes γ L p ρ δ))) ∧
      (∀ q, (FixedTimes γ L p ρ δ q).Nonempty →
        IsLeast (FixedTimes γ L p ρ δ q) (sInf (FixedTimes γ L p ρ δ q))) ∧
      (∀ u v, u ≠ v → (PairTimes γ L p ρ u v).Nonempty →
        IsLeast (PairTimes γ L p ρ u v) (sInf (PairTimes γ L p ρ u v))) := by
  obtain ⟨r,k,hr,hk,hfree⟩ := travel_free hg hp
  obtain ⟨r',k',hr',hk',hpair⟩ := travel_pair hg hp
  refine ⟨min r r',lt_min hr hr',?_⟩
  intro L ρ δ hL hρ hρr hδ hδr hc
  have hmin (t : ℝ) (ht : t ∈ FreeTimes γ L p ρ δ) : k * L ≤ t :=
    hfree L t ρ δ hL hρ.le (le_min_iff.mp hρr).1 hδ (le_min_iff.mp hδr).1 ht
  refine ⟨?_,?_,?_⟩
  · intro hn
    obtain ⟨hpos,hle⟩ := positive_time_inf hn (mul_pos hk hL) hmin
    refine ⟨⟨hpos,fun f hf => ?_⟩,hle⟩
    obtain ⟨q,_,hq⟩ := hc.at_inf hg hL hn hpos (f := f) isClosed_univ (by
      intro t ht
      obtain ⟨q,hq⟩ := ht.2 f hf
      exact ⟨q,mem_univ _,hq⟩)
    exact ⟨q,hq⟩
  · intro q hn
    have hsub : FixedTimes γ L p ρ δ q ⊆ FreeTimes γ L p ρ δ :=
      fun _ ht => ⟨ht.1,fun f hf => ⟨q,ht.2 f hf⟩⟩
    obtain ⟨hpos,hle⟩ := positive_time_inf hn (mul_pos hk hL) (fun t ht => hmin t (hsub ht))
    refine ⟨⟨hpos,fun f hf => ?_⟩,hle⟩
    obtain ⟨q',he,hq⟩ := hc.at_inf hg hL hn hpos (f := f) (A := {q}) isClosed_singleton
      (fun _ ht => ⟨q,rfl,ht.2 f hf⟩)
    exact (mem_singleton_iff.mp he) ▸ hq
  · intro u v hne hn
    obtain ⟨hu,hur⟩ := pair_initial_bound hL hρ.le hn
    have hρ' := (le_min_iff.mp hρr).2
    obtain ⟨hpos,hle⟩ := positive_time_inf hn (mul_pos hk' hL) (fun t ht =>
      (hpair L t ρ hL hρ.le hρ' u v hu (hur.trans hρ') hne ht).1)
    obtain ⟨v',he,hv⟩ := hc.at_inf hg hL hn hpos (f := const u) (A := {v})
      isClosed_singleton (fun _ ht => ⟨v,rfl,ht⟩)
    refine ⟨?_,hle⟩
    change Reach γ L _ p ρ (const u) v
    exact (mem_singleton_iff.mp he) ▸ hv

end Glass
