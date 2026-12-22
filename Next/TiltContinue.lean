import Next.RestartUniform
import Next.ContinueReduction

open Set Metric
open scoped ContDiff
namespace Glass

theorem tilt_continue : TiltContinue := by
  intro γ hg b hb hb' d r e V ρ hρ he ht hr hreg hV _ _ _ hsmall J hJ
  have hχ := chi_pos hg b
  have hk : r < d := div_lt_div_of_pos_right (by linarith only [hb]) hχ
  have hrp : 0 < r := div_pos (by linarith only [hb']) hχ
  let B := closedBall (V (-1/4)) (ρ/2)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hsub : B ⊆ closedBall (V (-1/4)) ρ := closedBall_subset_closedBall (half_le_self hρ.le)
  have hv (x : ℝ) : V x ∈ e.target ∧ ContDiffAt ℝ ∞ (flux γ ∘ e.symm) (V x) := by
    have hx := hsub (hsmall x).1
    exact ⟨ht hx,(hreg _ hx).2⟩
  obtain ⟨q,v,S,_,_,hs,hg'⟩ := Tilt.chart_data hg he hr hV hv
  have h₀ (x : ℝ) : V x ∈ B ∧ entropy γ (e.symm (V x)) = S x ∧
      1/EulerSound γ (e.symm (V x)) ≤ d-2*(d-r) := by
    refine ⟨(hsmall x).1,?_,(hsmall x).2.le.trans ?_⟩
    · rw [← (hg' x).1,gasState_entropy hg]
    · dsimp only [d,r]
      exact le_of_eq (by ring)
  obtain ⟨τ,hτ,H⟩ := ForwardGrid.restart_uniform hg he hr (show d = 1/chi γ b from rfl)
    hk hrp hJ hs (hV.of_le (by decide)) hB (hsub.trans ht) h₀
  refine ⟨τ,hτ,?_⟩
  intro T hT hU Y ho hy
  apply H T hT hU Y ho
  intro p hp
  obtain ⟨hm,hn,hc⟩ := hy p hp
  have hspeed := (hreg _ (hsub hm)).1.1
  exact ⟨hm,hn,(Tilt.strict_margin hχ hspeed rfl (hc _ (Or.inl rfl)).2).le⟩

theorem tilt_restart : TiltRestart :=
  restart_of_continue tilt_continue

theorem all_from_front (hf : ForwardAssembly) :
    TerminationTarget ∧ LocalTarget ∧ GlobalTarget :=
  all_from_assembly tilt_restart hf

end Glass

