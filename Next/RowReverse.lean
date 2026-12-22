import Next.RowFamily

/-! §§6,8–9. The small parameter ensuring separation is chosen
before the truncation depth n. -/
noncomputable section
open Set Filter
namespace Glass.LeafTable

def RowConstruction : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ H c₀ : ℝ, ∃ H₀ φ : ℝ → ℝ,
    512 ≤ H ∧ 0 < c₀ ∧ IsCutProfile H₀ ∧ ∃ hφ : IsLeafKernel φ,
    ∀ c ∈ Ioc (0:ℝ) c₀, ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ∈ Ioc (0:ℝ) b₀,
      ∀ n : ℕ, ∀ᶠ N : ℕ in atTop, ∀ hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16),
        RowModel γ H c b H₀ hφ n N hw

theorem sources_of_rows (hm : RowConstruction) : SourceConstruction := by
  intro γ hg
  obtain ⟨H,c₀,H₀,φ,hH,hc₀,hc,hφ,hr⟩ := hm γ hg
  have h₀ : 0 ≤ H := by linarith
  obtain ⟨ε,hε,hs⟩ := eventually_split hg h₀ hc
  refine ⟨H,min c₀ 1,H₀,φ,hH,lt_min hc₀ one_pos,hc,hφ,?_⟩
  intro c h
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h.2
  obtain ⟨b₀,hb₀,hb⟩ := hr c ⟨h.1,h₁⟩
  refine ⟨min b₀ ε,lt_min hb₀ hε,?_⟩
  intro b h' n
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h'.2
  filter_upwards [hb b ⟨h'.1,h₃⟩ n,hs b ⟨h'.1,h₄⟩ c ⟨h.1,h₂⟩,
    eventually_count h₀ n] with N he hex hf
  exact fun hw => (he hw).source hg hc h'.1.le hex hf

theorem reverse_of_rows (hm : RowConstruction) : ReverseTarget :=
  reverse_of_sources (sources_of_rows hm)

end Glass.LeafTable

