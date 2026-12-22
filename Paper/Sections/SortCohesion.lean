import Paper.Sections.SortedClock
import Paper.Sections.SortCosts
import Paper.Sections.SortTerminal

/-! §8.4. The update is independent of the sorting permutation if the
physical paths, labelled centres and local a-rates are independent.
No agreement of clock, generation table, or terminal balances is assumed. -/
noncomputable section
open Set Real MeasureTheory
open scoped Classical
namespace Glass.LeafTable

variable {H γ c b : ℝ} {N n : ℕ} {κ : Type} [Fintype κ] {H₀ φ : ℝ → ℝ}
    {σ ρ : Order H N n} {F G : Run H N n κ} {e : DyadicLabel N n ↪ κ}

structure SameMotion (e : DyadicLabel N n ↪ κ) (σ ρ : Order H N n)
    (F G : Run H N n κ) : Prop where
  path : F.U = G.U
  left : ∀ l, EqOn (F.a.X (σ.symm l)) (G.a.X (ρ.symm l)) (Icc 0 H)
  right : ∀ a, EqOn (F.d.X (e a)) (G.d.X (e a)) (Icc 0 H)
  rates : ∀ l, ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ y,
    (F.P t y).rate (la (σ.symm l)) = (G.P t y).rate (la (ρ.symm l))

theorem same_data {x : Domain H c b N n} {h : x ∈ chamber σ} {k : x ∈ chamber ρ}
    {τ υ : Fin (count H N n) → ℝ}
    (hc : IsCutProfile H₀) (h₀ : 0 ≤ H)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (hH : H * √(meshWidth 0 N) ≤ 1/2)
    (hf : Raw γ e σ F (⟨x,h⟩ : Branch c b σ)) (hg : Raw γ e ρ G (⟨x,k⟩ : Branch c b ρ))
    (hs : SameMotion e σ ρ F G) :
    SameData e σ ρ (finish H₀ φ e σ F (⟨x,h⟩ : Branch c b σ) τ)
      (finish H₀ φ e ρ G (⟨x,k⟩ : Branch c b ρ) υ) := by
  have hm := mass_of_local hf hg hs.rates
  exact ⟨hs.path,hs.left,hs.right,fun l _ => hm l (left_mem_Icc.mpr h₀),
    terminal_of_local (F := F) (G := G) h₀ hf hg (fun l _ => hs.rates l),
    costTable_eq hc hw hH hf hg hs.left hm hs.right⟩

end Glass.LeafTable
