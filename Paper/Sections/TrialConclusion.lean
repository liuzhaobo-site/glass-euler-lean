import Paper.Sections.StationarySign
import Paper.Sections.StrengthZero
import Paper.Sections.BookRefined
import Paper.Sections.BookCharges
import Paper.Sections.BookSystem

/-! §8.2. Acoustic strength, transverse estimates and (8.5).
At zero initial mass we use arbitrarily small positive upper budgets. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

def TrialConclusion (γ H V h B : ℝ) (p : State) : Prop :=
  ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
      {P : ℝ → ℝ → CrossingBook ι κ ν}
      {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
      {R : ℝ → Labels ι κ ν → GasMatrix},
      BookMotion a d k γ p U A v m R → TrialData a d k P →
      BookEquations a d k P γ U v R → bandsMass a d k 0 ≤ V →
      BookTrial a d k P h B ∧ TotalStrength a d k P (24*spendCoeff h B) (8*(2*B/h)) V ∧
      bandsMass a d k H ≤ 2*V ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i, 0 ≤ (P t x).yad l i) ∧
      (∑ l, ∫ t in Icc 0 H, |debit P H l t|) ≤ 4*(2*B/h)*V*k.total H ∧
      ((∀ r, k.m r 0 = 0) →
        k.total H ≤ 16*(32*shockCoeff γ*(2*B/h))*V^3 * ∑ l, a.m l 0)

theorem trial_conclusion (hg : 1 < γ) (hp : p 1 = 0) (hH : 0 ≤ H) :
    let h := stateMatrix γ p 0 0
    ∃ η B, 0 < η ∧ 0 < B ∧ ∀ V ∈ Icc (0:ℝ) η, TrialConclusion γ H V h B p := by
  intro h
  have hh : 0 < h := exp_pos _
  obtain ⟨δ,B,hδ,hB,he⟩ := point_estimates hg hh
  obtain ⟨η,hη,hu⟩ := strength_range hg hp hH hδ h B
  refine ⟨η,B,hη,hB,?_⟩
  intro V hv ι κ ν _ _ _ a d k P U A v m R hm hd eq h₀
  have pos (w : ℝ) (hw : w ∈ Ioc (0:ℝ) η) (ha : bandsMass a d k 0 ≤ w) :
      BookTrial a d k P h B ∧ TotalStrength a d k P (24*spendCoeff h B) (8*(2*B/h)) w := by
    have hr := hu w ⟨hw.1.le,hw.2⟩
    apply hd.bootstrap hH hw.1 hh hB.le hr.spend ha
    exact fun T ht hb => (eq.prefix hm hg hw.1 hr.jumps hr.columns he hr.fields ht hb).1
  have allV : BookTrial a d k P h B ∧
      TotalStrength a d k P (24*spendCoeff h B) (8*(2*B/h)) V := by
    rcases hv.1.eq_or_lt with hz|hV
    · subst V
      exact strength_zero hη hH hh hB.le fun w hw => pos w hw (h₀.trans hw.1.le)
    exact pos V ⟨hV,hv.2⟩ h₀
  obtain ⟨ht,hs⟩ := allV
  have hr := hu V hv
  have hb := hs.bound hH hv.1 hr.spend
  have hr' := hu η (right_mem_Icc.mpr hη.le)
  have hm' := (pos η (right_mem_Ioc.mpr hη) (h₀.trans hv.2)).2.bound hH hη.le hr'.spend
  refine ⟨ht,hs,hb,eq.sign hm hg hH hη hr' he hm',
    ht.totalCharges hH hh hB.le hs.bands.td,?_⟩
  intro hz
  rcases hv.1.eq_or_lt with h0|hV
  · simpa [← h0] using hs.bands.tk
  have hd' := shockCoeff_pos hg
  exact ht.refinedStationary hs hH hh hB.le hV.le hr.mass hr.absorb hz
    (by positivity) (eq.prefix hm hg hV hr.jumps hr.columns he hr.fields
      (right_mem_Icc.mpr hH) hb).2

end Glass
