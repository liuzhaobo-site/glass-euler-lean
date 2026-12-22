import Paper.Sections.Motion

/-! (8.7) on any trial interval. The cubic stationary budget follows
from (8.5); no assumption on the final total or stationary mass is used. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped ENNReal Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

theorem trial_bound (hg : 1 < γ) (hp : Physical γ p) (hp₀ : p 1 = 0) (hH : 0 ≤ H) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ V ∈ Icc (0:ℝ) η,
    ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
      {P : ℝ → ℝ → CrossingBook ι κ ν}
      {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
      {R : ℝ → Labels ι κ ν → GasMatrix},
      BookMotion a d k γ p U A v m R → TrialData a d k P →
      BookEquations a d k P γ U v R → bandsMass a d k 0 ≤ V →
      (∀ r, k.m r 0 = 0) →
      ∀ t ∈ Icc 0 H, (∀ x, |entropy γ (U t x)-entropy γ p| ≤ C*V^3) ∧
        (∃ b ∈ Icc (0:ℝ) (C*V), (∀ x, ‖U t x-p‖ ≤ b) ∧
          eVariationOn (U t) univ ≤ ENNReal.ofReal (C*V-b)) ∧
        ∀ L : ℝ, Near L p (C*V) (U t) := by
  obtain ⟨s,_,D,hs,_,hD,hr⟩ := refined hg hp₀ hH
  obtain ⟨δ,C,hδ,hC,hu⟩ := trialBound (J := D) hg hp hH
  refine ⟨min (min s δ) 1,C,lt_min (lt_min hs hδ) one_pos,hC,?_⟩
  intro V hv ι κ ν _ _ _ a d k P U A v m R hm hd eq h₀ hz
  obtain ⟨hv',h₁⟩ := le_min_iff.mp hv.2
  obtain ⟨ha,hb⟩ := le_min_iff.mp hv'
  obtain ⟨hmax,_,hk⟩ := hr V ⟨hv.1,ha⟩ hm hd eq h₀
  refine hu V ⟨hv.1,hb⟩ (hm.finalSystem hg hH hmax ?_)
  have hzero := left_mem_Icc.mpr hH
  have hi : (∑ l, a.m l 0) ≤ 1 := by
    have he : a.total 0 = ∑ l, a.m l 0 := by simp [TrialBand.total,runningMass]
    unfold bandsMass at h₀
    linarith only [he,h₀,h₁,d.nonneg_total hzero,k.nonneg_total hzero]
  have hv₀ := hv.1
  exact (hk hz).trans (mul_le_of_le_one_right (by positivity) hi)

end Glass
