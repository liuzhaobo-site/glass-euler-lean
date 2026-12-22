import Paper.Sections.StrongTrial

/-! §9.3. The convergence clause follows from (9.5), regularity of
the finite trials and the endpoint and update conditions. -/
open Set MeasureTheory Metric
namespace Glass

theorem reverse_family_of_strong {γ H C b c : ℝ}
    (hg : 1 < γ) (hh : 0 < H) (hr : 0 < C*b)
    (hp : closedBall (reference γ) (C*b) ⊆ {u | Physical γ u}) (J : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V ∈ Icc (0:ℝ) δ, ∀ A₀ : ℝ, ∀ D : Test → ℝ,
    ∀ k₀ : ℕ → ℕ, (∀ n, 0 < k₀ n) → (∀ n, n ≤ k₀ n) →
    ∀ d : ∀ n k, k₀ n ≤ k → ReverseData k c b,
    (∀ n k h, ReverseConditions γ C H (d n k h)) →
    (∀ n k h U, FixedTrial (d n k h) U →
      StrongTrial γ H V J A₀ (trialError c b n k) D (reference γ) U) →
    ReverseFamily γ c b C H := by
  obtain ⟨δ,hδ,h⟩ := trial_estimate_of_strong hg hh.le
    (show Physical γ (reference γ) from hp (mem_closedBall_self hr.le)) J
  refine ⟨δ,hδ,?_⟩
  intro V hv A₀ D k₀ h₀ h₁ d hc hd
  obtain ⟨M,G,he⟩ := h V hv A₀ D
  apply reverse_family_of_estimates hg hh hr hp k₀ h₀ h₁ d hc M G
  intro n k h U hu
  have hf := hd n k h U hu
  refine he _ (by unfold trialError; positivity) U hf ?_
  have hb : Budget 1 H (reference γ) (C*b) U := by
    obtain ⟨w,y,hy,heq⟩ := hu
    rw [heq]
    exact ((hc _ _ h).2.2.2.2.2 w y hy).2.1
  exact bounded_state_integral hf.1 (strip_ball hr hf.1 hb.2)
    (entropy_measurable γ) ((entropy_smooth hg).continuousOn.mono hp)

end Glass
