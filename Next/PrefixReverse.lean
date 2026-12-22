import Next.MatrixRegular
import Next.PrefixInward
import Next.EvolutionReverse

/-! The mass bootstrap suffices for the reverse construction.
No regularity or continuation hypotheses on the vector field are needed here. -/
open Set Filter
namespace Glass.LeafTable

def PrefixConstruction : Prop :=
  ∀ γ : ℝ, 1 < γ → ∀ r δ C K D, RowRange γ r δ C K D →
    ∀ H₀ φ : ℝ → ℝ, IsCutProfile H₀ → IsLeafKernel φ →
    ∃ H c₀ : ℝ, 512 ≤ H ∧ 0 < c₀ ∧
    ∀ c ∈ Ioc (0:ℝ) c₀, ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ∈ Ioc (0:ℝ) b₀,
      ∀ n : ℕ, ∀ᶠ N : ℕ in atTop, ∀ hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16),
        ∀ hN : 0 < N, ∀ σ : Order H N n,
          PrefixCap γ H₀ φ hw (actualBook γ H₀ φ c b σ hN) r (44*b)

theorem evolution_of_prefix (hp : PrefixConstruction) : EvolutionConstruction := by
  intro γ hg r δ C K D hr H₀ φ hc hφ
  obtain ⟨H,c₀,hH,h₀,he⟩ := hp γ hg r δ C K D hr H₀ φ hc hφ
  obtain ⟨η,hη,hδ,hi⟩ := hr.inward_of_cap hg hH
  refine ⟨H,c₀,hH,h₀,?_⟩
  intro c h
  obtain ⟨b₀,hb₀,hb⟩ := he c h
  refine ⟨min b₀ (η/44),by positivity,?_⟩
  intro b hb' n
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb'.2
  have hpos := hb'.1
  have hB : 44*b ∈ Ioc (0:ℝ) η := ⟨by positivity,by linarith⟩
  filter_upwards [hb b ⟨hpos,h₁⟩ n,TrialLabels.eventually_fine H n] with N hcap hf
  intro hw hn σ
  refine ⟨4*H,44*b,by linarith,by linarith,hB.2.trans hδ,?_⟩
  exact hr.actual_cells hg hc hφ hf.2.2 (hB.2.trans hδ) (hi hc hφ hB (hcap hw hn σ))

theorem reverse_of_prefix (hp : PrefixConstruction) : ReverseTarget :=
  reverse_of_evolution (evolution_of_prefix hp)

end Glass.LeafTable
