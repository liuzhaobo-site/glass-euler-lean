import Paper.Sections.Free

/-! The free control time as the variation budget tends to zero, §§1 and 2.2. -/

open Filter Asymptotics
open scoped Topology
namespace Glass

/-- The smallness constant is chosen before the length and the radius
function. The inverse square comparison allows constants depending on L. -/
theorem scaling_of_termination (term : TerminationTarget) :
    ∀ γ : ℝ, 1 < γ → ∀ p : State, Physical γ p →
      ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 0 < L → ∀ δ : ℝ → ℝ,
        (∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < δ ρ ∧ δ ρ ≤ c*ρ) →
        ((∃ B : ℝ, 0 < B ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
            sInf (FreeTimes γ L p ρ (δ ρ)) ≤ B) ↔
          δ =O[𝓝[>] (0 : ℝ)] (fun ρ => ρ ^ 3)) ∧
        ((∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
            m*ρ ≤ δ ρ ∧ δ ρ ≤ M*ρ) →
          ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
            b/ρ^2 ≤ sInf (FreeTimes γ L p ρ (δ ρ)) ∧
              sInf (FreeTimes γ L p ρ (δ ρ)) ≤ B/ρ^2) := by
  intro γ hg p hp
  obtain ⟨c,r,a,A,hc,hr,ha,hA,est⟩ := free_inf_of_termination term hg hp
  refine ⟨c,hc,?_⟩
  intro L hL δ hδ
  let T (ρ : ℝ) := sInf (FreeTimes γ L p ρ (δ ρ))
  have hpos : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ := self_mem_nhdsWithin
  have h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < δ ρ ∧
      a * L * (1 + δ ρ / ρ ^ 3) ≤ T ρ ∧ T ρ ≤ A * L * (1 + δ ρ / ρ ^ 3) := by
    filter_upwards [hpos, hδ, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
      with ρ hρ hd hρr
    obtain ⟨_,hl,hu⟩ := est L ρ (δ ρ) hL hρ (le_of_lt hρr) hd.1 hd.2
    rw [mul_assoc, mul_assoc A]
    exact ⟨hd.1,hl,hu⟩
  constructor
  · rw [← bounded_time_iff ha hA hL h]
    constructor
    · rintro ⟨B,_,hB⟩
      exact ⟨B,hB⟩
    · rintro ⟨B,hB⟩
      exact ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _),
        hB.mono fun _ h' => h'.trans (le_max_right _ _)⟩
  · rintro ⟨m,M,hm,hM,hcomp⟩
    refine ⟨a*L*m,A*L*(1+M),by positivity,by positivity,?_⟩
    filter_upwards [hpos,h,hcomp,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with ρ hρ h' hd hρ₁
    have hlow : m / ρ^2 ≤ 1 + δ ρ / ρ^3 := by
      apply le_trans _ (le_add_of_nonneg_left zero_le_one)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hd.1 (sq_nonneg ρ)]
    have hupp : 1 + δ ρ / ρ^3 ≤ (1 + M) / ρ^2 := by
      rw [add_div]
      apply add_le_add
      · rw [le_div_iff₀ (by positivity), one_mul]
        exact pow_le_one₀ hρ.le (le_of_lt hρ₁)
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right hd.2 (sq_nonneg ρ)]
    rw [mul_div_assoc, mul_div_assoc (A*L)]
    exact ⟨(mul_le_mul_of_nonneg_left hlow (mul_pos ha hL).le).trans h'.2.1,
      h'.2.2.trans (mul_le_mul_of_nonneg_left hupp (mul_pos hA hL).le)⟩

end Glass
