import SoundField12
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Glass.TrainMesh12
open New12 Launch12 Walk12 Walk12.Chain
variable {γ b r u v : ℝ} {n : ℕ} {R : Set State}
  {X : ↥(offsets n) → ℝ → ℝ} {G : ↥(offsets n) → Path}

theorem actual_launch (hg : 1 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {b r u v : ℝ} {n : ℕ} {R : Set State}
      {X : ↥(offsets n) → ℝ → ℝ} {G : ↥(offsets n) → Path},
    0 < b → b ≤ ε → IsCompact R → R ⊆ {z | Physical γ z} →
    (∀ a, TimeContinuous 6 8 (G a)) →
    (∀ a t, t ∈ Icc (0:ℝ) 2 → ∀ᵐ y ∂dx 6, G a t y ∈ R) →
    (∀ a t, t ∈ Icc (0:ℝ) 2 → Clear γ b u v (X a t+3) (G a t)) →
    (∀ a, MainMotion γ b r (X a)) → (∀ a, X a 0 = 0) →
    2*max u v < b → 7*r ≤ b/32 → width n b ≤ 1/8 → 4*v+b^2 ≤ b/32 →
    (∀ a (δ : ℝ), 0 < δ → ∀ᶠ z in 𝓝 a, ∀ t ∈ Icc (0:ℝ) 2,
      l1 6 (G a t) (G z t) ≤ δ) →
    ∃ (a : ↥(offsets n)) (s : Fin n → ℝ) (Y : Fin n → ℝ → ℝ) (W : Path) (B : ℝ),
      (∀ t ∈ Icc (0:ℝ) 2, SliceEq 6 (W t) (G a t)) ∧
      Markers b (edges n) (freeze (X a)) (profileField γ W) s Y ∧
      (∀ i, -Y i 0 = a.val i) ∧
      StrictMono a.val ∧ (∀ i, a.val i ∈ Ioo (0:ℝ) (1/4)) ∧
      (∀ t ∈ Icc (0:ℝ) (4/3), ∀ᵐ y, |profileField γ W t y| ≤ B) := by
  obtain ⟨ε,hε,go⟩ := self_consistent hg
  refine ⟨ε,hε,?_⟩
  intro b r u v n R X G hb hb' hR hp hi hr hs hm hz hgap hbnd hw hv hc
  obtain ⟨B,W,he,hD⟩ := launch_data hg hR hp hi hr hs hm hz hgap hbnd hw hv hc
  obtain ⟨a,s,Y,hmark,hoff,hordered,hpos⟩ := go hb hb' hD
  exact ⟨a,s,Y,W a,B,he a,hmark,hoff,hordered,hpos,hD.bound a⟩
end Glass.TrainMesh12

