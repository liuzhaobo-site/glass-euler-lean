import Next.CellModel

/-! §§6,8–9. Reduction of the reverse problem to cell allocation. -/
noncomputable section
open Set Filter
namespace Glass.LeafTable

def CellConstruction : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ H c₀ : ℝ, ∃ H₀ φ : ℝ → ℝ,
    512 ≤ H ∧ 0 < c₀ ∧ IsCutProfile H₀ ∧ ∃ hφ : IsLeafKernel φ,
    ∀ c ∈ Ioc (0:ℝ) c₀, ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ∈ Ioc (0:ℝ) b₀,
      ∀ n : ℕ, ∀ᶠ N : ℕ in atTop, ∀ hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16),
        CellModel γ H c b H₀ hφ n N hw

theorem rows_of_cells (hm : CellConstruction) : RowConstruction := by
  intro γ hg
  obtain ⟨H,c₀,H₀,φ,hH,hc₀,hc,hφ,hr⟩ := hm γ hg
  refine ⟨H,c₀,H₀,φ,hH,hc₀,hc,hφ,?_⟩
  intro c h
  obtain ⟨b₀,hb₀,hb⟩ := hr c h
  refine ⟨b₀,hb₀,?_⟩
  intro b h' n
  filter_upwards [hb b h' n] with N he
  exact fun hw => (he hw).rows hg hc (by linarith)

theorem reverse_of_cells (hm : CellConstruction) : ReverseTarget :=
  reverse_of_rows (rows_of_cells hm)

end Glass.LeafTable
