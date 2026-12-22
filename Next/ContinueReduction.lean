import Next.StartTilted
import Next.AssemblyReduction

open Set Metric
open scoped ContDiff
namespace Glass
namespace ForwardGrid

/-- Only the continuation from an already constructed positive wedge. -/
def continue_step (γ b d r ρ : ℝ) (g : State → State) (V : ℝ → State) : Prop :=
  ∀ J : ℝ, 0 < J → ∃ τ : ℝ, 0 < τ ∧
    ∀ T : ℝ, 4 < T → T < 12 → ∀ Y, evolves γ d r T g V Y →
      (∀ w ∈ wedge T d r, Y w ∈ closedBall (V (-1/4)) (ρ/2) ∧
        ‖fderiv ℝ Y w‖ ≤ J ∧
        let c := EulerSound γ (g (Y w))
        ∀ s : ℝ, s = -c ∨ s = 0 ∨ s = c →
          0 ≤ s/(1+s/chi γ b) ∧ (d-r)*(s/(1+s/chi γ b)) < 1/2) →
      ∃ Y', evolves γ d r (T+τ) g V Y' ∧ EqOn Y' Y (wedge T d r)


theorem step_of_continue {γ b d r ρ : ℝ} {g : State → State} {V : ℝ → State}
    (hi : ∃ τ : ℝ, 0 < τ ∧ ∃ Z, evolves γ d r (4+τ) g V Z)
    (hc : continue_step γ b d r ρ g V) : local_step γ b d r ρ g V := by
  intro J hJ
  obtain ⟨a,ha,Y,hY⟩ := hi
  obtain ⟨b',hb,H⟩ := hc J hJ
  refine ⟨min a b',lt_min ha hb,⟨Y,hY.1,?_⟩,?_⟩
  · intro w hw
    exact hY.2 w (wedge_mono (add_le_add le_rfl (min_le_left a b')) hw)
  · intro T hT hT' X hX hbnd
    obtain ⟨Z,hZ,he⟩ := H T hT hT' X hX hbnd
    exact ⟨Z,⟨hZ.1,fun w hw => hZ.2 w (wedge_mono
      (add_le_add le_rfl (min_le_right a b')) hw)⟩,he⟩

end ForwardGrid

def TiltContinue : Prop :=
  ∀ γ : ℝ, 1 < γ → ∀ b : ℝ, 0 < b → b ≤ 1/4 →
  let d := 1/chi γ b
  let r := (1-b/64)/chi γ b
  ∀ (e : OpenPartialHomeomorph State State) (V : ℝ → State) (ρ : ℝ), 0 < ρ →
    (∀ x, e x = gammaFlux γ b x) →
    closedBall (V (-1/4)) ρ ⊆ e.target →
    (∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y) →
    (∀ y ∈ closedBall (V (-1/4)) ρ,
        TiltStrict γ b e.symm y ∧ ContDiffAt ℝ ∞ (flux γ ∘ e.symm) y) →
    ContDiff ℝ ∞ V →
    (∀ k : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedDeriv k V x‖ ≤ M) →
    (∀ x ≤ -1/4, V x = V (-1/4)) → (∀ x ≥ 5/4, V x = V (5/4)) →
    (∀ x, V x ∈ closedBall (V (-1/4)) (ρ/2) ∧
      1 / EulerSound γ (e.symm (V x)) < (1-b/32)/chi γ b) →
    ForwardGrid.continue_step γ b d r ρ e.symm V


theorem restart_of_continue (hc : TiltContinue) : TiltRestart := by
  intro γ hg b hb hb' d r e V ρ hρ he ht hr hreg hV hbd hl hu hsmall
  have hchi := chi_pos hg b
  have hrd : r < d := div_lt_div_of_pos_right (by linarith only [hb]) hchi
  have hv (x : ℝ) : V x ∈ e.target ∧ ContDiffAt ℝ ∞ (flux γ ∘ e.symm) (V x) := by
    have hx := closedBall_subset_closedBall (half_le_self hρ.le) (hsmall x).1
    exact ⟨ht hx,(hreg (V x) hx).2⟩
  have hspeed (x : ℝ) : 1 / EulerSound γ (e.symm (V x)) < 1/chi γ b :=
    (hsmall x).2.trans (div_lt_div_of_pos_right (by linarith only [hb]) hchi)
  exact ForwardGrid.step_of_continue (ForwardGrid.start_tilted hg he hr hrd hV hv hspeed)
    (hc γ hg b hb hb' e V ρ hρ he ht hr hreg hV hbd hl hu hsmall)

theorem all_from_continue (hc : TiltContinue) (hf : ForwardAssembly) :
    TerminationTarget ∧ LocalTarget ∧ GlobalTarget :=
  all_from_assembly (restart_of_continue hc) hf

end Glass

