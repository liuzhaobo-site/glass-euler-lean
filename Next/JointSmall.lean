import Paper.Sections.Joint

/-! §6.1. Choose a single weight parameter for the mesh budget and
the strict interior estimate in the joint fixed point argument. -/

open Real
namespace Glass

theorem joint_small {γ C D c₁ : ℝ} (hg : 1 < γ) (hC : 0 < C)
    (hD : 0 ≤ D) (h₁ : 0 < c₁) :
    ∃ c : ℝ, 0 < c ∧ c ≤ c₁ ∧ c ≤ 1/2 ∧ C*c^3 ≤ 1 ∧ C*(3+D)*√c < shockCoeff γ / 4 := by
  have hA : 0 < C*(3+D) := by positivity
  have hq : 0 < shockCoeff γ / 4 / (C*(3+D)) :=
    div_pos (div_pos (shockCoeff_pos hg) (by norm_num)) hA
  obtain ⟨c,hc,hs⟩ := exists_between
    (show 0 < min c₁ (min (1/2) (min (1/C) ((shockCoeff γ / 4 / (C*(3+D)))^2)))
      from lt_min h₁ (lt_min (by norm_num) (lt_min (by positivity) (pow_pos hq 2))))
  simp only [lt_min_iff] at hs
  obtain ⟨hc₁,hhalf,hcube,hcut⟩ := hs
  refine ⟨c,hc,hc₁.le,hhalf.le,(le_div_iff₀' hC).mp ?_,
    (lt_div_iff₀' hA).mp ((Real.sqrt_lt' hq).mpr hcut)⟩
  exact (pow_le_of_le_one hc.le (by linarith only [hhalf]) (by decide : (3:ℕ) ≠ 0)).trans
    hcube.le

end Glass
