import Next.ActualModel

/-! §§6,8–9. Reduction of the reverse problem to cell allocation. -/
noncomputable section
open Set Filter
namespace Glass.LeafTable

def ActualConstruction : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ H c₀ : ℝ, ∃ H₀ φ : ℝ → ℝ,
    512 ≤ H ∧ 0 < c₀ ∧ IsCutProfile H₀ ∧ IsLeafKernel φ ∧
    ∀ c ∈ Ioc (0:ℝ) c₀, ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ∈ Ioc (0:ℝ) b₀,
      ∀ n : ℕ, ∀ᶠ N : ℕ in atTop, ∀ hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16),
        ∀ hN : 0 < N, ActualModel γ H c b H₀ φ n hN hw

theorem cells_of_actual (hm : ActualConstruction) : CellConstruction := by
  intro γ hg
  obtain ⟨H,c₀,H₀,φ,hH,hc₀,hc,hφ,hr⟩ := hm γ hg
  refine ⟨H,c₀,H₀,φ,hH,hc₀,hc,hφ,?_⟩
  intro c h
  obtain ⟨b₀,hb₀,hb⟩ := hr c h
  refine ⟨b₀,hb₀,?_⟩
  intro b h' n
  filter_upwards [hb b h' n,TrialLabels.eventually_fine H n,eventually_gt_atTop 0]
    with N he hf hN
  exact fun hw => (he hw hN).cells hg hc hφ hf.2.2

theorem reverse_of_actual (hm : ActualConstruction) : ReverseTarget :=
  reverse_of_cells (cells_of_actual hm)

end Glass.LeafTable
