import Paper.Sections.SmoothRuns
import Paper.Sections.CellFamily

/-! Lemma 6.1. The only asymptotic estimates in the hypothesis are the
two residuals of (9.5). Mesh thresholds may depend on the generation. -/
open Set
namespace Glass

def CellConstruction : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ H c₀ : ℝ, 512 ≤ H ∧ 0 < c₀ ∧
    ∀ c ∈ Ioc (0:ℝ) c₀, ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ∈ Ioc (0:ℝ) b₀,
      ∃ L : ℝ, ∃ k₀ : ℕ → ℕ, (∀ n, 0 < k₀ n) ∧
        ∀ n N, k₀ n ≤ N → SmoothRuns γ H c b L n N

theorem reverse_target_of_cells (ha : CellConstruction) : ReverseTarget := by
  intro γ hg
  obtain ⟨H,c₀,hH,hc₀,h⟩ := ha γ hg
  have hh : 0 < H := by linarith
  obtain ⟨ε,c₁,C,hε,hc₁,hC,he⟩ := reverse_family_of_cells hg hH
  obtain ⟨η,hη,hm⟩ := precision_of_smooth hg hh.le
  refine ⟨C,H,min c₀ (min c₁ 1),hC,hh,by positivity,?_⟩
  intro c hc hc'
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hc'
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  obtain ⟨b₀,hb₀,hb⟩ := h c ⟨hc,h₁⟩
  refine ⟨min b₀ (min ε η),by positivity,?_⟩
  intro b hp hs
  obtain ⟨hs₁,hs₂⟩ := le_min_iff.mp hs
  obtain ⟨hs₃,hs₄⟩ := le_min_iff.mp hs₂
  obtain ⟨L,k₀,hk,hf⟩ := hb b ⟨hp,hs₁⟩
  exact he b ⟨hp,hs₃⟩ c ⟨hc,h₃⟩ L k₀ hk fun n N hn =>
    hm b ⟨hp,hs₄⟩ c ⟨hc,h₄⟩ L n N (hf n N hn)

end Glass
