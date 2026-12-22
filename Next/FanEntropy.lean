import Next.SpaceEntropy
import Next.CharacteristicBound
import Next.FanSpread

open Set Real
namespace Glass

/-- Quadratic entropy defect of either rarefaction family for every
speed in the closed fan interval, uniform over a compact state set. -/
theorem fan_entropy {γ : ℝ} (hg : 1 < γ) {E Q : State → ℝ} (h : EntropyPair γ E Q)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {i : Fin 3}, i = 0 ∨ i = 2 → ∀ (p : ℝ × ℝ × ℝ)
    {σ s : ℝ}, 0 < σ → PositiveSpeed γ i σ p s →
    (∀ r ∈ Icc (0:ℝ) σ, spaceWave γ i r p ∈ K) →
    let u := rowGas γ p
    let w := rowGas γ (spaceWave γ i σ p)
    |Q w - Q u - s * (E w - E u)| ≤ C*σ^2 := by
  obtain ⟨M,hM,hm⟩ := characteristic_bound hg h hK
  have hc : Continuous (fun p : ℝ × ℝ × ℝ => acousticC γ p.1 p.2.2) := by
    unfold acousticC cOut
    simp only [div_eq_mul_inv]
    fun_prop
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 B * M,mul_pos (lt_max_of_lt_left one_pos) hM,?_⟩
  intro i hi p σ s hs hv hp u w
  let ε : ℝ := if i = 0 then -1 else 1
  have he : ε^2 = 1 := by unfold ε; split <;> norm_num
  have hw : w = gasState γ (simpleQ ε p.1 σ) (simpleV γ ε p.1 p.2.1 p.2.2 σ) p.2.2 := by
    unfold w
    rw [spaceWave_simple hg hi hs.le]
    rfl
  rw [hw,show max 1 B * M * σ^2 = max 1 B * σ * M * σ by ring]
  refine rarefaction_defect hg he h _ _ _ _ hs.le ?_ ?_
  · have hb (r : ℝ) (hr : r ∈ Icc (0:ℝ) σ) :
        acousticC γ (spaceWave γ i r p).1 (spaceWave γ i r p).2.2 ≤ max 1 B := by
      have hb' := hB _ (hp r hr)
      rw [Real.norm_eq_abs] at hb'
      exact (le_abs_self _).trans (hb'.trans (le_max_right _ _))
    intro r hr
    have h₁ := fan_spread hg hi p hs hv hb r hr
    rw [spaceWave_simple hg hi hr.1,fanSpeed,ite_eq_right (show i ≠ 1 by omega)] at h₁
    exact h₁
  · intro r hr
    have h₁ := hm _ (hp r hr) ε he
    rw [spaceWave_simple hg hi hr.1] at h₁
    exact h₁

end Glass

