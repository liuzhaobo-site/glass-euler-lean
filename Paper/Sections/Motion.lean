import Paper.Sections.TrialConclusion
import Paper.Sections.PrincipalFactors
import Paper.Sections.StationaryFactors

/-! Lemma 8.1. Given a trial, prove (8.2)–(8.4) for every label.
No assumption of a solution operator or of uniqueness in time.
Principal a and d labels are recognized by their actual absence of
debits and of ordinary credits, respectively, up to null sets. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

theorem total (hg : 1 < γ) (hp : p 1 = 0) (hH : 0 ≤ H) :
    ∃ η C K D : ℝ, 0 < η ∧ 0 < C ∧ 0 < K ∧ 0 < D ∧ ∀ V ∈ Icc (0:ℝ) η,
    ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
      {P : ℝ → ℝ → CrossingBook ι κ ν}
      {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
      {R : ℝ → Labels ι κ ν → GasMatrix},
      BookMotion a d k γ p U A v m R → TrialData a d k P →
      BookEquations a d k P γ U v R → bandsMass a d k 0 ≤ V →
      TotalStrength a d k P C K V ∧ PrincipalFactors a d P K V ∧
        (StationaryMeasurable P H → StationaryFactors k P D V) := by
  let h := stateMatrix γ p 0 0
  have hh : 0 < h := exp_pos _
  obtain ⟨η,B,hη,hB,hs⟩ := trial_conclusion hg hp hH
  refine ⟨η,24*spendCoeff h B,8*(2*B/h),8*(36*B),hη,
    by unfold spendCoeff; positivity,by positivity,by positivity,?_⟩
  intro V hv ι κ ν _ _ _ a d k P U A v m R hm hd eq h₀
  obtain ⟨ht,hu,_,hy,_⟩ := hs V hv hm hd eq h₀
  exact ⟨hu,ht.principals hu hH hh hB.le,fun hw =>
    ht.stationaryFactors hw hu.bands hH hh hB.le hy⟩

/-- (8.5). The estimate for debits also holds for nonzero initial k. -/
theorem refined (hg : 1 < γ) (hp : p 1 = 0) (hH : 0 ≤ H) :
    ∃ η C D : ℝ, 0 < η ∧ 0 < C ∧ 0 < D ∧ ∀ V ∈ Icc (0:ℝ) η,
    ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
      {P : ℝ → ℝ → CrossingBook ι κ ν}
      {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
      {R : ℝ → Labels ι κ ν → GasMatrix},
      BookMotion a d k γ p U A v m R → TrialData a d k P →
      BookEquations a d k P γ U v R → bandsMass a d k 0 ≤ V →
      bandsMass a d k H ≤ 2*V ∧
      (∑ l, ∫ t in Icc 0 H, |debit P H l t|) ≤ C*V*k.total H ∧
      ((∀ r, k.m r 0 = 0) → k.total H ≤ D*V^3 * ∑ l, a.m l 0) := by
  let h := stateMatrix γ p 0 0
  have hh : 0 < h := exp_pos _
  have hc := shockCoeff_pos hg
  obtain ⟨η,B,hη,hB,hs⟩ := trial_conclusion hg hp hH
  refine ⟨η,4*(2*B/h),16*(32*shockCoeff γ*(2*B/h)),hη,by positivity,by positivity,?_⟩
  intro V hv ι κ ν _ _ _ a d k P U A v m R hm hd eq h₀
  obtain ⟨_,_,hb,_,hc',hk⟩ := hs V hv hm hd eq h₀
  exact ⟨hb,hc',hk⟩

end Glass
