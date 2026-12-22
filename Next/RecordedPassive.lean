import Next.RecordedCompact
import Next.WindowSize
import Next.IntervalPassive

open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace Glass

set_option maxHeartbeats 600000 in
theorem recorded_passive {γ J : ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (hg : 1 < γ) (hK : IsCompact K) (hJ : 1 ≤ J) :
    ∃ C ε D : ℝ, 0 < C ∧ 0 < ε ∧ 0 < D ∧
    ∀ {L W H M S : ℝ} {F : ℕ → Path} {δ B : ℕ → ℝ} {f : Profile},
    let p := reference γ
    let V := initialSize p (fun y => f (L*y))
    let A := initialSize (soundPair γ p) (fun y => soundPair γ (f (L*y)))
    0 < L → L ≤ 2 → 0 < H → 0 ≤ S → 0 ≤ W →
    closedBall p (2*(C*H)) ⊆ {u | Physical γ u} →
    Tendsto δ atTop (𝓝 0) → Tendsto B atTop (𝓝 0) →
    (∀ n, 0 ≤ B n) → (∀ n, M + B n ≤ H) →
    (∀ n, AnchoredTrial γ L 8 (δ n) M (B n) S K p (F n)) →
    (∀ n, RecordedTrial γ L (J*A) (J*V) W (B n) p (F n)) →
    Near L p ε f → Tendsto (fun n => l1 L (F n 0) f) atTop (𝓝 0) →
    ∃ U : Path, Budget L 8 p (2*(C*H)) U ∧ LipBound L 8 (C*H*S) U ∧
      Admissible γ L 8 U ∧ SliceEq L (U 0) f ∧
      let u := fun t y => p2 γ (U t y) - p2 γ p
      ENNReal.ofReal V = eLpNorm (fun y => U 0 y - p) ∞ (dx L) + tv L (U 0) ∧
      ENNReal.ofReal A = eLpNorm (u 0) ∞ (dx L) + tv2 L (u 0) ∧
      (∀ t ∈ Icc (0:ℝ) 8, eLpNorm (u t) ∞ (dx L) + tv2 L (u t) ≤ ENNReal.ofReal (D*A)) ∧
      (∀ t ∈ Icc (0:ℝ) 8, ∃ g : ℝ → ℝ,
        (fun y => entropy γ (U t y) - entropy γ (U 0 y)) =ᵐ[dx L] g ∧
        (⨆ y ∈ Ioo (0:ℝ) L, ENNReal.ofReal |g y|) + eVariationOn g (Ioo 0 L) ≤
          ENNReal.ofReal (D*A^3)) ∧
      eLpNorm (u 4) ∞ (dx L) + tv2 L (u 4) ≤ ENNReal.ofReal (D*A*V) := by
  obtain ⟨C,hC,hs⟩ := recorded_compact hg hK
  obtain ⟨ε,D,hε,hD,ht⟩ := interval_passive hg hJ
  refine ⟨C,ε,D,hC,hε,hD,?_⟩
  intro L W H M S F δ B f p V A hL hl hH hS hW hk hd hb hb' hm ha hr hf hinit
  obtain ⟨U,hu,hv,had,he,htrack⟩ := hs hL hH hS hW hk hd hb hb' hm ha hr hf.1 hinit
  have eV : initialSize p (windowPath L U 0) = V := window_size_congr hL he id p
  have eA : initialSize (soundPair γ p) (soundPair γ ∘ windowPath L U 0) = A :=
    window_size_congr hL he (soundPair γ) (soundPair γ p)
  have h₀ := near_slice_eq hf (EventuallyEq.symm he)
  refine ⟨U,hu,hv,had,he,?_⟩
  rw [← eV, ← eA] at htrack ⊢
  exact ht hL hl U h₀ htrack

end Glass
