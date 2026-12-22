import Paper.Sections.KinematicRuns

/-! Lemma 6.1. Sufficient construction using the velocity and launch
laws with no estimate of the weak residual among the inputs. -/
open Set Filter
namespace Glass

def KinematicConstruction : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ H c₀ : ℝ, ∃ H₀ φ : ℝ → ℝ,
    512 ≤ H ∧ 0 < c₀ ∧ IsCutProfile H₀ ∧ IsLeafKernel φ ∧
    ∀ c ∈ Ioc (0:ℝ) c₀, ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ∈ Ioc (0:ℝ) b₀,
      ∀ n : ℕ, ∀ᶠ N : ℕ in atTop, KinematicRuns γ H c b H₀ φ n N

theorem dynamics_of_kinematics (ha : KinematicConstruction) : DynamicConstruction := by
  intro γ hg
  obtain ⟨H,c₀,H₀,φ,hH,hc₀,hc,hφ,hr⟩ := ha γ hg
  obtain ⟨ε,K,hε,_,hs⟩ := dynamics_of_kinematic_runs (φ := φ) hg
    (show 0 ≤ H by linarith) hc
  refine ⟨H,min c₀ 1,H₀,φ,hH,lt_min hc₀ zero_lt_one,hc,hφ,?_⟩
  intro c h
  obtain ⟨h₀,h₁⟩ := le_min_iff.mp h.2
  obtain ⟨b₀,hb₀,hb⟩ := hr c ⟨h.1,h₀⟩
  refine ⟨min b₀ ε,lt_min hb₀ hε,?_⟩
  intro b h'
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h'.2
  refine ⟨K,fun n => ?_⟩
  filter_upwards [hb b ⟨h'.1,h₂⟩ n] with N he
  exact hs b ⟨h'.1,h₃⟩ c ⟨h.1,h₁⟩ n N he

theorem reverse_target_of_kinematics (ha : KinematicConstruction) : ReverseTarget :=
  reverse_target_of_dynamics (dynamics_of_kinematics ha)

end Glass
