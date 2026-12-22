import Next.WedgeFirst

open Real Set Metric
namespace Glass.ForwardGrid

/-- Exact tilted conservation laws on the closed wedge including its base. -/
def evolves (γ d r T : ℝ) (g : State → State) (V : ℝ → State)
    (Y : Tilt.Plane → State) : Prop :=
  (∀ x, Y (0,x) = V x) ∧ ∀ w ∈ wedge T d r, Tilt.TiltedAt γ g Y w

/-- Uniform positive time step for initial data and for restarting a
classical solution whose states, derivatives and speeds are controlled. -/
def local_step (γ b d r ρ : ℝ) (g : State → State) (V : ℝ → State) : Prop :=
  ∀ J : ℝ, 0 < J → ∃ τ : ℝ, 0 < τ ∧
    (∃ Y, evolves γ d r (4+τ) g V Y) ∧
    ∀ T : ℝ, 4 < T → T < 12 → ∀ Y, evolves γ d r T g V Y →
      (∀ w ∈ wedge T d r, Y w ∈ closedBall (V (-1/4)) (ρ/2) ∧
        ‖fderiv ℝ Y w‖ ≤ J ∧
        let c := EulerSound γ (g (Y w))
        ∀ s : ℝ, s = -c ∨ s = 0 ∨ s = c →
          0 ≤ s/(1+s/chi γ b) ∧ (d-r)*(s/(1+s/chi γ b)) < 1/2) →
      ∃ Y', evolves γ d r (T+τ) g V Y' ∧ EqOn Y' Y (wedge T d r)

theorem reach_wedge {γ b d r ρ : ℝ} {g : State → State} {V : ℝ → State}
    (hs : local_step γ b d r ρ g V) {J : ℝ} (hJ : 0 < J)
    (ha : ∀ T : ℝ, 4 < T → ∀ Y, evolves γ d r T g V Y →
      ∀ w ∈ wedge T d r, Y w ∈ closedBall (V (-1/4)) (ρ/2) ∧
        ‖fderiv ℝ Y w‖ ≤ J ∧
        let c := EulerSound γ (g (Y w))
        ∀ s : ℝ, s = -c ∨ s = 0 ∨ s = c →
          0 ≤ s/(1+s/chi γ b) ∧ (d-r)*(s/(1+s/chi γ b)) < 1/2) :
    ∃ Y, evolves γ d r 12 g V Y := by
  obtain ⟨τ,hτ,⟨Y₀,h₀⟩,hstep⟩ := hs J hJ
  have hit (n : ℕ) : ∃ T : ℝ, 4 < T ∧ (12 ≤ T ∨ 4+τ+n*τ ≤ T) ∧
      ∃ Y, evolves γ d r T g V Y := by
    induction n with
    | zero => exact ⟨4+τ,by linarith only [hτ],Or.inr (by simp),Y₀,h₀⟩
    | succ n ih =>
      obtain ⟨T,hT,hb,Y,hY⟩ := ih
      rcases le_or_gt 12 T with h|h
      · exact ⟨T,hT,Or.inl h,Y,hY⟩
      obtain ⟨Z,hZ,_⟩ := hstep T hT h Y hY (ha T hT Y hY)
      refine ⟨T+τ,by linarith only [hT,hτ],Or.inr ?_,Z,hZ⟩
      rw [Nat.cast_succ]
      linarith only [hb.resolve_left h.not_ge]
  obtain ⟨n,hn⟩ := exists_nat_gt (8/τ)
  obtain ⟨T,_,h,Y,hY⟩ := hit n
  have hT : 12 ≤ T := h.elim id (fun h' => by
    linarith only [hτ,h',(div_lt_iff₀ hτ).mp hn])
  exact ⟨Y,hY.1,fun w hw => hY.2 w (wedge_mono hT hw)⟩

end Glass.ForwardGrid
