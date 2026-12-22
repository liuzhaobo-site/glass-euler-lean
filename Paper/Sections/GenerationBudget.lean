import Paper.Sections.CompUpdate
import Paper.Sections.GenerationInputs
import Paper.Sections.Refined

/-! §9.1. No fixed point is needed for the compensator update
to preserve the budget. The constants precede c, n and all label sets. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}


private theorem budget_scale {b c C D W R : ℝ} (hb : 0 ≤ b) (hc : c ≤ 1)
    (hC : 0 < C) (hD : 0 < D)
    (hw : W ≤ D*(11*b)^3 * (3*generationMass c b 0))
    (hr : R ≤ C*(11*b)*W) :
    W ≤ (3*11^3*D)*b^6 ∧ R ≤ (3*11^4*C*D)*b^4*generationMass c b 0 := by
  constructor
  · have hm : generationMass c b 0 ≤ b^3 := by
      rw [generationMass,pow_zero,div_one]
      exact mul_le_of_le_one_left (by positivity) (Real.sqrt_le_one.mpr hc)
    exact hw.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 3))
      (by positivity)).trans_eq (by ring))
  exact hr.trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring))

theorem generation_budget (hg : 1 < γ) (hp : p 1 = 0) (hH : 0 ≤ H) :
    ∃ ε E F : ℝ, 0 < ε ∧ 0 < E ∧ 0 < F ∧
    ∀ b ∈ Icc (0:ℝ) ε, ∀ c : ℝ, c ≤ 1 → ∀ n : ℕ,
    ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
      {P : ℝ → ℝ → CrossingBook ι κ ν}
      {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
      {R : ℝ → Labels ι κ ν → GasMatrix},
      BookMotion a d k γ p U A v m R → MeasurableRows P →
      a.Balances (spaceRate P ∘ la) → d.Balances (spaceRate P ∘ ld) →
      k.Balances (spaceRate P ∘ lk) →
      BookEquations a d k P γ U v R → GenerationInputs a d k c b n 4 →
      bandsMass a d k 0 ≤ 11*b ∧
      (∫ x, bandDensity k.X k.m k.φ H x) ≤ E*b^6 ∧
      (∀ J : Finset ι, (∑ l ∈ J, compUpdate P H l) ≤ F*b^4*generationMass c b 0) ∧
      F*b^4*generationMass c b 0 ≤ generationMass c b 0 := by
  let h := stateMatrix γ p 0 0
  have hh : 0 < h := exp_pos _
  obtain ⟨η,B,hη,hB,hu⟩ := trial_conclusion hg hp hH
  let C := 4*(2*B/h)
  let D := 16*(32*shockCoeff γ*(2*B/h))
  let F := 3*11^4*C*D
  have hC : 0 < C := by unfold C; positivity
  have hD : 0 < D := by
    have := shockCoeff_pos hg
    unfold D
    positivity
  have hF : 0 < F := by unfold F; positivity
  refine ⟨min 1 (min (η/11) (1/F)),3*11^3*D,F,by positivity,by positivity,hF,?_⟩
  intro b hb c hc n ι κ ν _ _ _ a d k P U A v m R hm hw ha hd hk eq hi
  obtain ⟨hb₀,hb₁,hbη,hbF⟩ := show 0 ≤ b ∧ b ≤ 1 ∧ b ≤ η/11 ∧ b ≤ 1/F from
    ⟨hb.1,(le_min_iff.mp hb.2).1,le_min_iff.mp (le_min_iff.mp hb.2).2⟩
  obtain ⟨ha₀,h₀⟩ := hi.bounds ⟨hb₀,hb₁⟩ hc
  norm_num at h₀
  have hsum : (∑ l, a.m l 0) ≤ 3*generationMass c b 0 := by
    simpa [TrialBand.total,runningMass] using ha₀
  obtain ⟨data,_⟩ := MeasurableRows.data a d k hw ha hd hk
  obtain ⟨ht,_,_,_,hr,hk'⟩ := hu (11*b) ⟨by positivity,by linarith⟩ hm data eq h₀
  have hmass : k.total H ≤ D*(11*b)^3 * (3*generationMass c b 0) :=
    (hk' hi.1).trans (mul_le_mul_of_nonneg_left hsum (show 0 ≤ D*(11*b)^3 by positivity))
  obtain ⟨he,hf⟩ := budget_scale hb₀ hc hC hD hmass hr
  refine ⟨h₀,(k.density_total (right_mem_Icc.mpr hH)).2.trans he,
    fun J => (ht.comp_sum hH J).trans hf,?_⟩
  have hfb : F*b^4 ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hF).mp ((pow_le_of_le_one hb₀ hb₁ (by decide : 4 ≠ 0)).trans hbF)
  exact mul_le_of_le_one_left (by unfold generationMass; positivity) hfb

end Glass
