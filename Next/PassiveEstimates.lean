import Next.PassiveAcoustic
import Next.EntropyApprox

open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Glass

/-- Equation (4.2) on the unit observation interval, conditional on
the indicated finite approximations with normalized strength budgets.
The event counts, graph vertices and approximation sequences are free
to vary with the observation time. -/
theorem passive_estimates {γ : ℝ} (hg : 1 < γ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {A V : ℝ}, 0 ≤ A → A ≤ 1/2 → 0 ≤ V → V ≤ 1 →
    ∀ (m : ℝ → ℕ → ℕ) (x : ∀ t n, Fin (m t n) → ℝ)
      (f : ∀ t n, Fin (m t n) → SliceFront) (fresh : ∀ n, Fin (m 4 n) → ℝ)
      (U : Path) (p : State),
    let u := fun t y => p2 γ (U t y) - p2 γ p
    (∀ t ∈ Icc (0:ℝ) 8, ∀ n,
      (∀ i, (f t n i).Small γ V) ∧
      (∑ i, (((f t n i).deltaState γ).2.1 - ((f t n i).deltaState γ).1)) = 0 ∧
      (∑ i, (|(f t n i).left|+|(f t n i).right|)) ≤ A ∧
      (∑ i, (f t n i).extra) ≤ A*V) →
    (∀ n, (∀ i, 0 ≤ fresh n i) ∧ (∑ i, fresh n i) ≤ A*V ∧
      (∀ i, fresh n i < |(f 4 n i).left| → DirectFlight (-1) 1 (x 4 n i) false) ∧
      (∀ i, fresh n i < |(f 4 n i).right| → DirectFlight (-1) 1 (x 4 n i) true)) →
    (∀ t ∈ Icc (0:ℝ) 8, Integrable (u t) (dx 1) ∧
      Tendsto (fun n => ∫ y, ‖acousticSlice γ (x t n) (f t n) y - u t y‖ ∂dx 1)
        atTop (𝓝 0)) →
    ∀ {W : ℝ}, 0 ≤ W → (∀ t ∈ Icc (0:ℝ) 8, EntropyApprox γ A 8 W (U 0) (U t)) →
    (∀ t ∈ Icc (0:ℝ) 8, eLpNorm (u t) ∞ (dx 1) + tv2 1 (u t) ≤ ENNReal.ofReal (D*A)) ∧
    (∀ t ∈ Icc (0:ℝ) 8, ∃ g : ℝ → ℝ,
      (fun y => entropy γ (U t y) - entropy γ (U 0 y)) =ᵐ[dx 1] g ∧
      (⨆ y ∈ Ioo (0:ℝ) 1, ENNReal.ofReal |g y|) + eVariationOn g (Ioo 0 1) ≤
        ENNReal.ofReal (D*A^3)) ∧
    eLpNorm (u 4) ∞ (dx 1) + tv2 1 (u 4) ≤ ENNReal.ofReal (D*A*V) := by
  obtain ⟨C,hC,h⟩ := passive_acoustic hg
  let D := max C (16 * shockCoeff γ)
  refine ⟨D,hC.trans_le (le_max_left _ _),?_⟩
  intro A V ha hR hv hv' m x f fresh U p u hs hf ht W hw hE
  obtain ⟨h₁,h₂⟩ := h ha hv hv' m x f fresh U p hs hf ht
  have hD : C*A ≤ D*A := mul_le_mul_of_nonneg_right (le_max_left _ _) ha
  refine ⟨fun t h₀ => (h₁ t h₀).trans (ENNReal.ofReal_le_ofReal hD),?_,
    h₂.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hD hv))⟩
  intro t h₀
  obtain ⟨g,hg',hb⟩ := entropy_of_rows hg hR hw (hE t h₀)
  exact ⟨g,hg',hb.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))⟩

end Glass

