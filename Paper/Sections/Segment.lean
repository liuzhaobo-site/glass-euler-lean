import Paper.Sections.Characteristics
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section
open Real Set
namespace Glass

def segmentState (γ : ℝ) (a b : State) (s : ℝ) : State :=
  gasState γ (log (pressure γ a) + s * (log (pressure γ b) - log (pressure γ a)))
    (a 1 + s * (b 1 - a 1)) (entropy γ a + s * (entropy γ b - entropy γ a))

theorem segmentContinuous (γ : ℝ) (a b : State) : Continuous (segmentState γ a b) := by
  suffices hh : Continuous (fun x => WithLp.ofLp (segmentState γ a b x)) from
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hh
  apply continuous_pi
  intro i
  fin_cases i
  all_goals
    simp [segmentState, gasState, conserved, triple, gasTau]
    fun_prop

/-- Select the compact set before requesting a prescribed distance between steps. -/
theorem subdividePath {γ : ℝ} (hg : 1 < γ) {a b : State} (ha : Physical γ a)
    (hb : Physical γ b) (he : entropy γ a < entropy γ b) :
    ∃ K : Set State, IsCompact K ∧ K ⊆ {p | Physical γ p} ∧
      ∀ r : ℝ, 0 < r → ∃ n : ℕ, 0 < n ∧ ∃ u : ℕ → State, u 0 = a ∧ u n = b ∧
        (∀ i ≤ n, u i ∈ K) ∧ ∀ i < n, ‖u (i+1) - u i‖ < r ∧
          entropy γ (u (i+1)) - entropy γ (u i) = (entropy γ b - entropy γ a) / n ∧
          0 < entropy γ (u (i+1)) - entropy γ (u i) := by
  let F := segmentState γ a b
  have hF : Continuous F := segmentContinuous _ _ _
  refine ⟨F '' Icc 0 1, isCompact_Icc.image hF, ?_, ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact gasState_physical hg _ _ _
  intro r hr
  obtain ⟨d,hd,hm⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous hF.continuousOn) r hr
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / d)
  have hn' : 0 < (n : ℝ) := (by positivity : (0:ℝ) < 1/d).trans hn
  have hn'' : 0 < n := by exact_mod_cast hn'
  have hstep : 1 / (n : ℝ) < d := by
    rw [div_lt_iff₀ hn', mul_comm]
    exact (div_lt_iff₀ hd).mp hn
  have hi (i : ℕ) (h : i ≤ n) : (i : ℝ) / n ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hn').mpr (by exact_mod_cast h)⟩
  refine ⟨n,hn'',fun i => F (i / (n : ℝ)),?_,?_,fun i h => ⟨_,hi i h,rfl⟩,?_⟩
  · simpa [F, segmentState] using gasState_surj hg ha
  · simpa [F, segmentState, div_self hn'.ne'] using gasState_surj hg hb
  intro i h
  have hs : ((i+1 : ℕ) : ℝ) / n - i / (n : ℝ) = 1 / n := by push_cast; ring
  refine ⟨?_,?_⟩
  · rw [← dist_eq_norm]
    apply hm _ (hi _ h) _ (hi i h.le)
    rw [Real.dist_eq, hs, abs_of_pos (by positivity)]
    exact hstep
  · simp only [F, segmentState, gasState_entropy hg]
    have hpos := div_pos (sub_pos.mpr he) hn'
    constructor
    · linear_combination (entropy γ b - entropy γ a) * hs
    · convert hpos using 1
      linear_combination (entropy γ b - entropy γ a) * hs

end Glass
