import Next.WaveEntropy
import Next.SpaceWave
import Paper.Sections.EntropyFlux

noncomputable section
namespace Glass

def rowGas (γ : ℝ) (p : ℝ × ℝ × ℝ) : State :=
  gasState γ p.1 p.2.1 p.2.2

/-- The incident state lies on the left for family zero and on the
right for family two. Contact discontinuities have speed zero. -/
def rowShockSpeed (γ : ℝ) (i : Fin 3) (σ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  if i = 0 then acousticC γ p.1 p.2.2 * (-chi γ (-σ))
  else if i = 1 then 0
  else
    let r := spaceWave γ i σ p
    acousticC γ r.1 r.2.2 * chi γ (-σ)

/-- Right minus left entropy jumps for compressive fronts and arbitrary contacts. -/
theorem space_entropy {γ : ℝ} (hg : 1 < γ) {E Q : State → ℝ} (h : EntropyPair γ E Q)
    (i : Fin 3) (p : ℝ × ℝ × ℝ) {σ : ℝ} (hs : σ ≤ 0 ∨ i = 1) :
    let u := rowGas γ p
    let w := rowGas γ (spaceWave γ i σ p)
    Q w - Q u ≤ rowShockSpeed γ i σ p * (E w-E u) := by
  fin_cases i
  · intro u w
    have hn : 0 ≤ -σ := neg_nonneg.mpr (hs.resolve_right (by decide))
    have he := (spaceWave_left_iff hg σ p _).mp rfl
    have hc := wave_entropy hg (ε := -1) (Or.inl rfl) h p.1 p.2.1 p.2.2 hn
    change Q w - Q u ≤ acousticC γ p.1 p.2.2 * (-chi γ (-σ)) * (E w-E u)
    rw [mul_neg, ← neg_mul]
    simp only [he, neg_one_mul, neg_nonneg, sub_nonpos] at hc
    exact hc
  · intro u w
    have he : flux γ u = flux γ w := (spaceWave_contact hg σ p).1
    obtain ⟨A,B,C,D,hQ⟩ := entropy_flux_classification hg h
    have hu : Physical γ u := gasState_physical hg _ _ _
    have hw : Physical γ w := gasState_physical hg _ _ _
    change Q w - Q u ≤ 0 * (E w-E u)
    rw [hQ w hw, hQ u hu, he, sub_self, zero_mul]
  · intro u w
    let r := spaceWave γ 2 σ p
    have hn : 0 ≤ -σ := neg_nonneg.mpr (hs.resolve_right (by decide))
    have he := (spaceWave_right_iff hg σ p r).mp rfl
    have hc := wave_entropy hg (ε := 1) (Or.inr rfl) h r.1 r.2.1 r.2.2 hn
    have hd : 0 ≤ Q u - Q w - rowShockSpeed γ 2 σ p * (E u-E w) := by
      simp only [he, one_mul] at hc
      exact hc
    rw [← neg_sub (Q u) (Q w), ← neg_sub (E u) (E w), mul_neg, neg_le_neg_iff]
    exact sub_nonneg.mp hd

end Glass
