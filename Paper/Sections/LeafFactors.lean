import Paper.Sections.LeafRate

/-! §8.2. Combine the signed balance with the transverse averages.
Principal gains and ordinary births have separate terms. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped NNReal
namespace Glass
variable {ι κ : Type} [Fintype ι] [Fintype κ] {i j j₂ : SpeedBand} {H V K : ℝ}
    (F : TrialBand ι j H) (G : TrialBand κ j₂ H)
    {m J Y φ : ℝ → ℝ} {L : ℝ≥0} {u : ℝ → ℝ → ℝ}

theorem leaf_factors (hij : i ≠ j) (hik : i ≠ j₂) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hy : LipschitzOnWith L Y (Icc 0 H)) (hv : InSpeedBand H i Y)
    (hc : Continuous φ) (hk : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x) (hp : (∫ x, φ x) = 1)
    (hf : F.total H ≤ 2*V) (hg : G.total H ≤ 2*V)
    (hm : ContinuousOn m (Icc 0 H))
    (hu : AEStronglyMeasurable (fun t => ∫ x, u t x) (volume.restrict (Icc 0 H)))
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, |u t x| ≤ K * (max (m t) 0 * φ (x-Y t)) *
      (bandDensity F.X F.m F.φ t x + bandDensity G.X G.m G.φ t x))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H)
    (ha : AbsolutelyContinuousOnInterval m s t) :
    let J := fun y => ∫ x, u y x
    let C := 8*K*V
    ((∀ᵐ y ∂volume.restrict (Icc s t), deriv m y ≤ J y) →
      max (m t) 0 ≤ exp C * max (m s) 0) ∧
    ((∀ᵐ y ∂volume.restrict (Icc s t), J y ≤ deriv m y) →
      exp (-C) * max (m s) 0 ≤ max (m t) 0) ∧
    ∀ b : ℝ → ℝ, 0 ≤ m s → IntervalIntegrable b volume s t →
      (∀ᵐ y ∂volume.restrict (Icc s t), 0 ≤ b y) →
      (∀ᵐ y ∂volume.restrict (Icc s t), deriv m y = J y + b y) →
      let a := leafCoefficient m J
      m t = exp (∫ y in s..t, a y) * m s +
        (∫ x in s..t, exp (∫ y in x..t, a y) * b x) ∧
      ∀ x ∈ Icc s t, exp (∫ y in x..t, a y) ∈ Icc (exp (-C)) (exp C) := by
  intro J C
  obtain ⟨hr,he⟩ := leaf_time_rate F G hij hik hH hK hy hv hc hk hn hp hf hg hm hu hb
  obtain ⟨hi,hx⟩ := rate_on_subinterval hs hst ht hr
  have he' := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs ht) he
  refine ⟨fun h => positive_balance_upper hst ha hi hx ?_,
    fun h => positive_balance_lower hst ha hi hx ?_,?_⟩
  · filter_upwards [he',h] with y hy' h' using h'.trans_eq hy'
  · filter_upwards [he',h] with y hy' h' using hy'.symm.trans_le h'
  intro b h₀ _ hn' hd a
  have hpos := balance_lower hst ha hi h₀ (by
    filter_upwards [he',hn',hd] with y hy' hy'' hy'''
    rw [hy''',show J y = _ from hy']
    exact le_add_of_nonneg_right hy'')
  refine ordinary_mass_of_rate hs hst ht hr ha ?_
  filter_upwards [he',hd,ae_restrict_mem measurableSet_Icc] with y h₁ h₂ h₃
  rw [h₂,show J y = _ from h₁,(hpos y h₃).2]

end Glass
