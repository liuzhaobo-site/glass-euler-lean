import Paper.Sections.MeasurableRows
import Paper.Sections.NoNegative
import Paper.Sections.BookExistence

/-! §7.4–8.2. Measurability of the routing indicators and scalar entries
provides all the space-time measurability hypotheses. Regularity and
existence of an ODE trajectory are separate from both estimates. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

/-- Pointwise existence, uniqueness, both bounds, entropy split and
the sign of the untruncated balances. -/
theorem allocation (hg : 1 < γ) (hp : p 1 = 0) (hH : 0 ≤ H) :
    let h := stateMatrix γ p 0 0
    ∃ δ α β η : ℝ, 0 < δ ∧ 0 < α ∧ 0 < β ∧ 0 < η ∧
    BookExistence γ h δ ∧ RowParameters γ h δ α β ∧
    ∀ V ∈ Icc (0:ℝ) η,
    ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
      {P : ℝ → ℝ → CrossingBook ι κ ν}
      {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
      {R : ℝ → Labels ι κ ν → GasMatrix},
      BookMotion a d k γ p U A v m R → MeasurableRows P →
      a.Balances (spaceRate P ∘ la) → d.Balances (spaceRate P ∘ ld) →
      k.Balances (spaceRate P ∘ lk) →
      BookEquations a d k P γ U v R → bandsMass a d k 0 ≤ V →
      ∀ t ∈ Icc 0 H, (∀ l, (∀ᵐ y ∂volume.restrict (Icc 0 H), ∀ᵐ x, (P y x).charge l = 0) →
        0 ≤ a.signedMass (spaceRate P ∘ la) l t) ∧
        (∀ i, 0 ≤ d.signedMass (spaceRate P ∘ ld) i t) ∧
        ∀ r, 0 ≤ k.signedMass (spaceRate P ∘ lk) r t := by
  intro h
  have hh : 0 < h := exp_pos _
  obtain ⟨δ,α,β,hδ,hα,hβ,he,hr⟩ := book_existence hg hh
  obtain ⟨η,_,hη,hB,ht⟩ := trial_conclusion hg hp hH
  refine ⟨δ,α,β,η,hδ,hα,hβ,hη,he,hr,?_⟩
  intro V hv ι κ ν _ _ _ a d k P U A v m R hm hw ha hd hk eq h₀
  obtain ⟨data,hk'⟩ := MeasurableRows.data a d k hw ha hd hk
  obtain ⟨hu,hs,_,hy,_⟩ := ht V hv hm data eq h₀
  exact hu.nonnegative hk' hs.bands hH hh hB.le hy

/-- All conclusions of Lemma 8.1, including both kinds of ordinary
births, under the measurable version of the trial equations. -/
theorem total_strength (hg : 1 < γ) (hp : p 1 = 0) (hH : 0 ≤ H) :
    ∃ η C K D : ℝ, 0 < η ∧ 0 < C ∧ 0 < K ∧ 0 < D ∧ ∀ V ∈ Icc (0:ℝ) η,
    ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
      {P : ℝ → ℝ → CrossingBook ι κ ν}
      {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
      {R : ℝ → Labels ι κ ν → GasMatrix},
      BookMotion a d k γ p U A v m R → MeasurableRows P →
      a.Balances (spaceRate P ∘ la) → d.Balances (spaceRate P ∘ ld) →
      k.Balances (spaceRate P ∘ lk) →
      BookEquations a d k P γ U v R → bandsMass a d k 0 ≤ V →
      TotalStrength a d k P C K V ∧ PrincipalFactors a d P K V ∧ StationaryFactors k P D V := by
  obtain ⟨η,C,K,D,hη,hC,hK,hD,ht⟩ := total hg hp hH
  refine ⟨η,C,K,D,hη,hC,hK,hD,?_⟩
  intro V hv ι κ ν _ _ _ a d k P U A v m R hm hw ha hd hk eq h₀
  obtain ⟨data,hk'⟩ := MeasurableRows.data a d k hw ha hd hk
  obtain ⟨hs,hp',hu⟩ := ht V hv hm data eq h₀
  exact ⟨hs,hp',hu hk'⟩

end Glass
