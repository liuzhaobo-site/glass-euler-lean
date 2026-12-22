import Next.SpaceEntropy

open Real Set
open scoped ContDiff
namespace Glass

/-- One constant controls both members of a smooth entropy pair
in log-pressure, velocity and entropy coordinates on a compact set. -/
theorem row_lipschitz {γ : ℝ} (hg : 1 < γ) {E Q : State → ℝ} (h : EntropyPair γ E Q)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ q ∈ K,
      |E (rowGas γ q) - E (rowGas γ p)| + |Q (rowGas γ q) - Q (rowGas γ p)| ≤ C * ‖q-p‖ := by
  have hu : ContDiff ℝ ∞ (rowGas γ) := by
    let F := fun p : ℝ × ℝ × ℝ => triple (gasTau γ p.1 p.2.2) p.2.1 (exp p.1)
    change ContDiff ℝ ∞ (conserved γ ∘ F)
    apply (conserved_smooth γ).comp
    apply (contDiff_piLp _).mpr
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => gasTau γ p.1 p.2.2)
      simp only [gasTau,div_eq_mul_inv]
      fun_prop
    · change ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1)
      fun_prop
    · change ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => exp p.1)
      fun_prop
  have hp (p : ℝ × ℝ × ℝ) : Physical γ (rowGas γ p) := gasState_physical hg _ _ _
  have he : ContDiff ℝ 1 (E ∘ rowGas γ) := (h.1.comp_contDiff hu hp).of_le (by decide)
  have hq : ContDiff ℝ 1 (Q ∘ rowGas γ) := (h.2.1.comp_contDiff hu hp).of_le (by decide)
  obtain ⟨A,hA⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    he.locallyLipschitz.locallyLipschitzOn
  obtain ⟨B,hB⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hq.locallyLipschitz.locallyLipschitzOn
  refine ⟨(A:ℝ)+(B:ℝ)+1,by positivity,?_⟩
  intro p hpk q hqk
  have hb := add_le_add (hA.norm_sub_le hqk hpk) (hB.norm_sub_le hqk hpk)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,← add_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

end Glass
