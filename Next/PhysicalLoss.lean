import Next.FanEntropy
import Next.WaveMagnitude
import Next.RowGasLipschitz

open Set
namespace Glass

noncomputable def fluxLoss (E Q : State → ℝ) (s : ℝ) (u w : State) :=
  Q w - Q u - s * (E w - E u)

def FrontAccuracy (γ δ : ℝ) (K : Set (ℝ × ℝ × ℝ)) (p : ℝ × ℝ × ℝ)
    (i : Fin 3) (σ s : ℝ) : Prop :=
  p ∈ K ∧ spaceWave γ i σ p ∈ K ∧ |σ| ≤ 1 ∧
    if σ ≤ 0 ∨ i = 1 then |s - rowShockSpeed γ i σ p| ≤ δ
    else σ ≤ δ ∧ PositiveSpeed γ i σ p s ∧ ∀ r ∈ Icc 0 σ, spaceWave γ i r p ∈ K

theorem physical_loss {γ : ℝ} (hg : 1 < γ) {E Q : State → ℝ} (h : EntropyPair γ E Q)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ × ℝ × ℝ) (i : Fin 3) (σ s δ : ℝ),
    FrontAccuracy γ δ K p i σ s →
    fluxLoss E Q s (rowGas γ p) (rowGas γ (spaceWave γ i σ p)) ≤ C * δ * |σ| := by
  obtain ⟨F,hF,hfan⟩ := fan_entropy hg h hK
  obtain ⟨W,hW,hw⟩ := wave_magnitude hg hK
  obtain ⟨D,hD,hd⟩ := row_lipschitz hg h hK
  refine ⟨max (D*W) F,lt_max_of_lt_right hF,?_⟩
  rintro p i σ s δ ⟨hp,hq,hσ,hv⟩
  let w := rowGas γ (spaceWave γ i σ p)
  let u := rowGas γ p
  let a := rowShockSpeed γ i σ p
  change Q w - Q u - s * (E w - E u) ≤ _
  split at hv
  · rename_i hn
    have hs : Q w - Q u ≤ a * (E w - E u) := space_entropy hg h i p hn
    have he : |E w - E u| ≤ D * (W * |σ|) :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans
        ((hd p hp _ hq).trans (mul_le_mul_of_nonneg_left (hw i p hp σ hσ) hD.le))
    have hδ := (abs_nonneg _).trans hv
    calc
      _ ≤ (a-s)*(E w-E u) := by linarith only [hs]
      _ ≤ |(a-s)*(E w-E u)| := le_abs_self _
      _ ≤ δ * (D * (W * |σ|)) := by
        rw [abs_mul,abs_sub_comm a s]
        exact mul_le_mul hv he (abs_nonneg _) hδ
      _ = D*W*δ*|σ| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ) (abs_nonneg _)
  · rename_i hn
    have hi : i = 0 ∨ i = 2 := by
      have : i ≠ 1 := fun he => hn (Or.inr he)
      omega
    have ht : 0 < σ := lt_of_not_ge fun hle => hn (Or.inl hle)
    have hk := hfan hi p ht hv.2.1 hv.2.2
    refine ((le_abs_self _).trans hk).trans ?_
    rw [abs_of_pos ht,pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right _ _) hv.1 ht.le (le_max_of_le_right hF.le)) ht.le

end Glass

