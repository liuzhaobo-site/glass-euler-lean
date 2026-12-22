import Next.PassiveEstimates
import Next.PassiveScale

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Glass

/-- The budgets concern total strengths, not norms of the limit. -/
def PassiveTracking (γ A V : ℝ) (U : Path) (p : State) : Prop :=
  ∃ (W : ℝ) (m : ℝ → ℕ → ℕ) (x : ∀ t n, Fin (m t n) → ℝ)
      (f : ∀ t n, Fin (m t n) → SliceFront) (fresh : ∀ n, Fin (m 4 n) → ℝ),
    let u := fun t y => p2 γ (U t y) - p2 γ p
    (∀ t ∈ Icc (0:ℝ) 8, ∀ n,
      (∀ i, (f t n i).Small γ V) ∧
      (∑ i, (((f t n i).deltaState γ).2.1 - ((f t n i).deltaState γ).1)) = 0 ∧
      (∑ i, (|(f t n i).left|+|(f t n i).right|)) ≤ A ∧
      (∑ i, (f t n i).extra) ≤ A*V) ∧
    (∀ n, (∀ i, 0 ≤ fresh n i) ∧ (∑ i, fresh n i) ≤ A*V ∧
      (∀ i, fresh n i < |(f 4 n i).left| → DirectFlight (-1) 1 (x 4 n i) false) ∧
      (∀ i, fresh n i < |(f 4 n i).right| → DirectFlight (-1) 1 (x 4 n i) true)) ∧
    (∀ t ∈ Icc (0:ℝ) 8, Integrable (u t) (dx 1) ∧
      Tendsto (fun n => ∫ y, ‖acousticSlice γ (x t n) (f t n) y - u t y‖ ∂dx 1)
        atTop (𝓝 0)) ∧
    0 ≤ W ∧ (∀ t ∈ Icc (0:ℝ) 8, EntropyApprox γ A 8 W (U 0) (U t))

/-- All three estimates with the actual two input scales. -/
theorem normalized_passive {γ K : ℝ} (hg : 1 < γ) (hK : 1 ≤ K) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ U : Path,
    let p := reference γ
    let V := initialSize p (U 0)
    let A := initialSize (soundPair γ p) (soundPair γ ∘ U 0)
    let u := fun t y => p2 γ (U t y) - p2 γ p
    Near 1 p ε (U 0) → PassiveTracking γ (K*A) (K*V) U p →
    ENNReal.ofReal V = eLpNorm (fun y => U 0 y - p) ∞ (dx 1) + tv 1 (U 0) ∧
    ENNReal.ofReal A = eLpNorm (u 0) ∞ (dx 1) + tv2 1 (u 0) ∧
    (∀ t ∈ Icc (0:ℝ) 8, eLpNorm (u t) ∞ (dx 1) + tv2 1 (u t) ≤ ENNReal.ofReal (D*A)) ∧
    (∀ t ∈ Icc (0:ℝ) 8, ∃ g : ℝ → ℝ,
      (fun y => entropy γ (U t y) - entropy γ (U 0 y)) =ᵐ[dx 1] g ∧
      (⨆ y ∈ Ioo (0:ℝ) 1, ENNReal.ofReal |g y|) + eVariationOn g (Ioo 0 1) ≤
        ENNReal.ofReal (D*A^3)) ∧
    eLpNorm (u 4) ∞ (dx 1) + tv2 1 (u 4) ≤ ENNReal.ofReal (D*A*V) := by
  obtain ⟨ε,hε,hs⟩ := passive_scale hg hK
  obtain ⟨C,hC,h⟩ := passive_estimates hg
  have hk : 0 < K := zero_lt_one.trans_le hK
  refine ⟨ε,C*K^3,hε,by positivity,?_⟩
  intro U p V A u h₀ H
  obtain ⟨hv,ha,hV,hA,ev,ea⟩ := hs (U 0) h₀
  obtain ⟨W,m,x,f,fresh,hs',hf,ht,hw,hE⟩ := H
  obtain ⟨h₁,h₂,h₃⟩ := h (mul_nonneg hk.le ha) hA (mul_nonneg hk.le hv) hV
    m x f fresh U p hs' hf ht hw hE
  refine ⟨ev,ea,?_,?_,?_⟩
  · intro t h'
    refine (h₁ t h').trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by nlinarith only [hK, mul_nonneg (sub_nonneg.mpr hK) (sq_nonneg K),
        mul_nonneg hk.le (sub_nonneg.mpr hK)] : K ≤ K ^ 3) hC.le) ha
  · intro t h'
    obtain ⟨g,hg',hb⟩ := h₂ t h'
    refine ⟨g,hg',hb.trans_eq ?_⟩
    congr 1
    ring
  · refine h₃.trans (ENNReal.ofReal_le_ofReal ?_)
    have hK' : K^2 ≤ K^3 := by
      nlinarith only [mul_nonneg (sq_nonneg K) (sub_nonneg.mpr hK)]
    linarith only [mul_le_mul_of_nonneg_right hK'
      (mul_nonneg (mul_nonneg hC.le ha) hv)]

end Glass

