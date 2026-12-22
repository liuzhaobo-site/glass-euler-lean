import Paper.Sections.FixedBalances

/-! §8.5. Actual spacetime witnesses from integrated balances. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

theorem integral_witness {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ H)
    {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {Good : ℝ → ℝ → Prop}
    (hgood : ∀ᵐ v ∂volume.restrict (Icc 0 H), ∀ᵐ x, Good v x)
    (hi : (∫ v in Icc s t, g v * ∫ x, f v x) ≠ 0) :
    ∃ v ∈ Icc s t, ∃ x, Good v x ∧ f v x ≠ 0 := by
  by_contra! hno
  apply hi
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs ht) hgood] with v hv he
  have hz : (∫ x, f v x) = 0 := integral_eq_zero_of_ae (he.mono (fun x hx => hno v hv x hx))
  rw [hz,mul_zero]
  rfl

variable {Good : ℝ → ℝ → Prop} {u C K : ℝ}

omit [Fintype ι] in
theorem future_witness (hgood : ∀ᵐ v ∂volume.restrict (Icc 0 H), ∀ᵐ x, Good v x)
    (l : ι) (hu : u ∈ Icc 0 H) (hp : 0 < ∫ s in Icc u H, debit P H l s) :
    ∃ s ∈ Icc u H, ∃ x, Good s x ∧ (P s x).charge l ≠ 0 := by
  apply integral_witness hu.1 le_rfl (g := fun _ => 1) hgood
  apply ne_of_eq_of_ne _ hp.ne'
  apply setIntegral_congr_fun measurableSet_Icc
  intro v hv
  dsimp only
  rw [one_mul,debit,indicator_of_mem (Icc_subset_Icc_left hu.1 hv)]

theorem TotalStrength.birth_witness (hs : TotalStrength a d k P C K V)
    (hgood : ∀ᵐ v ∂volume.restrict (Icc 0 H), ∀ᵐ x, Good v x)
    (i : κ) (hu : u ∈ Icc 0 H) (hz : d.m i 0 = 0) (hp : 0 < d.m i u) :
    ∃ s ∈ Icc 0 u, ∃ x, Good s x ∧ (P s x).birth i ≠ 0 := by
  have he := (hs.ordinary i 0 u le_rfl hu.1 hu.2).1
  rw [hz,mul_zero,zero_add,intervalIntegral.integral_of_le hu.1,
    ← integral_Icc_eq_integral_Ioc] at he
  apply integral_witness le_rfl hu.2
    (g := fun s => exp (∫ y in s..u, ordinaryExponent d P i y)) hgood
  apply ne_of_eq_of_ne _ (hp.trans_eq he).ne'
  apply setIntegral_congr_fun measurableSet_Icc
  intro v hv
  dsimp only
  rw [credit,indicator_of_mem (Icc_subset_Icc_right hu.2 hv)]

theorem StationaryFactors.source_witness (hs : StationaryFactors k P C V)
    (hgood : ∀ᵐ v ∂volume.restrict (Icc 0 H), ∀ᵐ x, Good v x)
    (r : ν) (hu : u ∈ Icc 0 H) (hz : k.m r 0 = 0) (hp : 0 < k.m r u) :
    ∃ s ∈ Icc 0 u, ∃ x, Good s x ∧ (P s x).source r ≠ 0 := by
  have he := (hs r 0 u le_rfl hu.1 hu.2).1
  rw [hz,mul_zero,zero_add,intervalIntegral.integral_of_le hu.1,
    ← integral_Icc_eq_integral_Ioc] at he
  exact integral_witness le_rfl hu.2
    (g := fun s => exp (∫ y in s..u, stationaryExponent k P r y)) hgood (hp.trans_eq he).ne'

end Glass
