import Next.IntervalTracking

open Set MeasureTheory
open scoped ENNReal
namespace Glass

/-- All constants precede the choice of interval. -/
theorem interval_passive {γ K : ℝ} (hg : 1 < γ) (hK : 1 ≤ K) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ {L : ℝ}, 0 < L → L ≤ 2 → ∀ U : Path,
    let p := reference γ
    let V := initialSize p (windowPath L U 0)
    let A := initialSize (soundPair γ p) (soundPair γ ∘ windowPath L U 0)
    let u := fun t y => p2 γ (U t y) - p2 γ p
    Near L p ε (U 0) → IntervalTracking γ L (K*A) (K*V) U p →
    ENNReal.ofReal V = eLpNorm (fun y => U 0 y - p) ∞ (dx L) + tv L (U 0) ∧
    ENNReal.ofReal A = eLpNorm (u 0) ∞ (dx L) + tv2 L (u 0) ∧
    (∀ t ∈ Icc (0:ℝ) 8, eLpNorm (u t) ∞ (dx L) + tv2 L (u t) ≤ ENNReal.ofReal (D*A)) ∧
    (∀ t ∈ Icc (0:ℝ) 8, ∃ g : ℝ → ℝ,
      (fun y => entropy γ (U t y) - entropy γ (U 0 y)) =ᵐ[dx L] g ∧
      (⨆ y ∈ Ioo (0:ℝ) L, ENNReal.ofReal |g y|) + eVariationOn g (Ioo 0 L) ≤
        ENNReal.ofReal (D*A^3)) ∧
    eLpNorm (u 4) ∞ (dx L) + tv2 L (u 4) ≤ ENNReal.ofReal (D*A*V) := by
  obtain ⟨ε,D,hε,hD,H⟩ := normalized_passive hg hK
  refine ⟨ε,D,hε,hD,?_⟩
  intro L hL hl U p V A u h₀ h
  obtain ⟨ev,ea,h₁,h₂,h₃⟩ := H (windowPath L U) (window_near hL h₀)
    (h.compress hL hl)
  refine ⟨ev.trans (window_state hL p U),ea.trans (window_pair hL γ p U 0),
    fun t ht => (window_pair hL γ p U t).symm.trans_le (h₁ t ht),?_,
    (window_pair hL γ p U 4).symm.trans_le h₃⟩
  intro t ht
  obtain ⟨g,he,hb⟩ := h₂ t ht
  obtain ⟨he',hb'⟩ := scalar_dilation hL he hb
  refine ⟨fun x => g (x/L),?_,hb'⟩
  filter_upwards [he'] with y hy
  change entropy γ (U t (L*(y/L))) - entropy γ (U 0 (L*(y/L))) = g (y/L) at hy
  rwa [mul_div_cancel₀ _ hL.ne'] at hy

end Glass

