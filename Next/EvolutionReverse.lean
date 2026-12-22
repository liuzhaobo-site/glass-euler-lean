import Next.ActualReverse
import Next.TieField

/-! §§6–9. No compatibility or readout hypothesis remains on solutions.
The radius and the uniform small-mass threshold are chosen before b and n. -/
noncomputable section
open Set Filter Real
namespace Glass.LeafTable

def EvolutionConstruction : Prop :=
  ∀ γ : ℝ, 1 < γ → ∀ r δ C K D, RowRange γ r δ C K D →
    ∀ H₀ φ : ℝ → ℝ, IsCutProfile H₀ → IsLeafKernel φ →
    ∃ H c₀ : ℝ, 512 ≤ H ∧ 0 < c₀ ∧
    ∀ c ∈ Ioc (0:ℝ) c₀, ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ∈ Ioc (0:ℝ) b₀,
      ∀ n : ℕ, ∀ᶠ N : ℕ in atTop, ∀ hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16),
        ∀ hN : 0 < N, ∀ σ : Order H N n, ∃ M B, 2*H < M ∧ 11*b < B ∧ B ≤ δ ∧
          ∃ k, CellBounds γ H₀ φ hw (actualBook γ H₀ φ c b σ hN) k M B r

theorem actual_of_evolution (he : EvolutionConstruction) : ActualConstruction := by
  intro γ hg
  obtain ⟨r,δ,C,K,D,hr⟩ := row_range hg
  obtain ⟨φ,hφ⟩ := exists_leaf_kernel
  obtain ⟨H,c₀,hH,hc₀,h⟩ := he γ hg r δ C K D hr smoothTransition φ smoothTransition_cut hφ
  refine ⟨H,c₀,smoothTransition,φ,hH,hc₀,smoothTransition_cut,hφ,?_⟩
  intro c hc
  obtain ⟨b₀,hb₀,hb⟩ := h c hc
  refine ⟨b₀,hb₀,?_⟩
  intro b h' n
  filter_upwards [hb b h' n] with N hN
  intro hw hn
  choose M B hbnd using hN hw hn
  exact ⟨r,δ,C,K,D,M,B,hr,hbnd,fun u _ _ _ => actual_ties γ smoothTransition φ hw hn u⟩

theorem reverse_of_evolution (he : EvolutionConstruction) : ReverseTarget :=
  reverse_of_actual (actual_of_evolution he)

end Glass.LeafTable
