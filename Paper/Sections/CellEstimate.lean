import Paper.Sections.ActiveCell
import Paper.Sections.CellWeakening

/-! §9.2. One threshold and one positive coefficient for every
active designated pair at every fixed precision. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}


theorem cell_estimate (hg : 1 < γ) (hp : p 1 = 0) (hH : 512 ≤ H) :
    let h := stateMatrix γ p 0 0
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ V ∈ Ioc (0:ℝ) η,
    ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
      {P : ℝ → ℝ → CrossingBook ι κ ν}
      {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
      {R : ℝ → Labels ι κ ν → GasMatrix},
      BookMotion a d k γ p U A v m R → MeasurableRows P →
      a.Balances (spaceRate P ∘ la) → d.Balances (spaceRate P ∘ ld) →
      k.Balances (spaceRate P ∘ lk) →
      BookEquations a d k P γ U v R → bandsMass a d k 0 ≤ V →
      ∀ {φ : ℝ → ℝ} {w c τ : ℝ} {l : ι} {i : κ} {r : ν},
      ActiveCell a d k P γ U v R φ w c l i r →
      (∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x, (P s x).charge l = 0) →
      AcousticBand H (-1) (a.X l) → AcousticBand H 1 (d.X i) →
      w ∈ Ioc (0:ℝ) (1/16) → τ ∈ Icc 0 H → |τ-H/2| ≤ 200 →
      a.X l τ = c → d.X i τ = c →
      CellCrossing γ h C (exp (-1)) (a.m l 0) (d.m i 0) H (w^5) (w^5) w c τ φ
        (a.X l) (d.X i) (a.m l) (d.m i) (stationaryBirth P r) ∧
      StationaryBalance 1 H (k.m r) (stationaryExponent k P r) (stationaryBirth P r) := by
  intro h
  have hh : 0 < h := exp_pos _
  have h₀ : 0 ≤ H := by linarith
  obtain ⟨δ,C,hδ,hC,hdes⟩ := designated_mix hg hh
  obtain ⟨β,hβ,hcol⟩ := uniform_columns hg hp h₀
  obtain ⟨η,B,hη,hB,hu⟩ := trial_conclusion hg hp h₀
  let K := 8*(2*B/h)
  let D := 8*(36*B)
  have hK : 0 < K := by unfold K; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨min η (min β (min (δ/2) (min (1/4) (min (1/K) (1/D))))),C,
    by positivity,hC,?_⟩
  intro V hv ι κ ν _ _ _ a d k P U A v m R hm hw ha hd hk eq hi φ w c τ l i r he hn
    ha' hd' hw' ht ht' hx hz
  obtain ⟨hu',hc,hδ',hv',hk₁,hk₂⟩ := show V ≤ η ∧ V ≤ β ∧ V ≤ δ/2 ∧ V ≤ 1/4 ∧
      V ≤ 1/K ∧ V ≤ 1/D by simpa only [le_min_iff] using hv.2
  obtain ⟨data,hmeas⟩ := MeasurableRows.data a d k hw ha hd hk
  obtain ⟨hb,hs,hfin,hy,_⟩ := hu V ⟨hv.1.le,hu'⟩ hm data eq hi
  have hall := he.allocation hg hm h₀ hB.le hv.1 (by linarith) hb hw hfin hy
    (hcol V ⟨hv.1.le,hc⟩) hdes
  have hkv : K*V ≤ 1 := (mul_comm K V).trans_le ((le_div_iff₀ hK).mp hk₁)
  have hdv : D*V ≤ 1 := (mul_comm D V).trans_le ((le_div_iff₀ hD).mp hk₂)
  exact hb.cell_pair hmeas hh hB.le hy hs (hb.principals hs h₀ hh hB.le)
    (by linarith) hkv hdv hn ha' hd' hw' hH ht ht' hx hz r hall

end Glass
