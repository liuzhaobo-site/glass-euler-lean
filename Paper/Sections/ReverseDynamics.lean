import Paper.Sections.DynamicRuns

/-! Lemma 6.1. It remains to construct the trial families and to
estimate their transport pairings. The compatibility bound is internal. -/
open Set Filter
namespace Glass

def DynamicConstruction : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ H c₀ : ℝ, ∃ H₀ φ : ℝ → ℝ,
    512 ≤ H ∧ 0 < c₀ ∧ IsCutProfile H₀ ∧ IsLeafKernel φ ∧
    ∀ c ∈ Ioc (0:ℝ) c₀, ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ∈ Ioc (0:ℝ) b₀,
      ∃ M : ℝ, ∀ n : ℕ, ∀ᶠ N : ℕ in atTop, DynamicRuns γ H c b M H₀ φ n N

theorem cells_of_dynamics (ha : DynamicConstruction) : CellConstruction := by
  intro γ hg
  obtain ⟨H,c₀,H₀,φ,hH,hc₀,hc,hφ,hr⟩ := ha γ hg
  obtain ⟨ε,c₁,K,hε,hc₁,_,hs⟩ := smooth_of_dynamics hg hH hc hφ
  refine ⟨H,min c₀ c₁,hH,lt_min hc₀ hc₁,?_⟩
  intro c h
  obtain ⟨h₀,h₁⟩ := le_min_iff.mp h.2
  obtain ⟨b₀,hb₀,hb⟩ := hr c ⟨h.1,h₀⟩
  refine ⟨min b₀ ε,lt_min hb₀ hε,?_⟩
  intro b h'
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h'.2
  obtain ⟨M,hM⟩ := hb b ⟨h'.1,h₂⟩
  have he (n : ℕ) : ∃ k : ℕ, ∀ N ≥ k, 0 < N ∧ SmoothRuns γ H c b (max K M) n N := by
    apply eventually_atTop.1
    filter_upwards [eventually_gt_atTop 0,hM n,hs b ⟨h'.1,h₃⟩ c ⟨h.1,h₁⟩ n]
      with N hN hF he
    exact ⟨hN,he M hF⟩
  choose k hk using he
  exact ⟨max K M,k,fun n => (hk n _ le_rfl).1,fun n N hN => (hk n N hN).2⟩

theorem reverse_target_of_dynamics (ha : DynamicConstruction) : ReverseTarget :=
  reverse_target_of_cells (cells_of_dynamics ha)

end Glass
