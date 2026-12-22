import Paper.Sections.Free

/-! Fixed-target reduction in §2.2. Both local constructions are uniform
on the same compact reference set. -/

open Set
namespace Glass

/-- The constant-state transfer at an entropy increment which may be zero,
including waiting to the specified time. -/
def ConstantControl : Prop :=
  ∀ γ : ℝ, 1 < γ → ∀ K : Set State, IsCompact K → K ⊆ {p | Physical γ p} →
    ∃ c r A : ℝ, 0 < c ∧ 0 < r ∧ 0 < A ∧
    ∀ p ∈ K, ∀ L ρ : ℝ, 0 < L → 0 < ρ → ρ ≤ r →
    ∀ u v : State, Physical γ u → Physical γ v → ‖u-p‖ ≤ c*ρ → ‖v-p‖ ≤ c*ρ →
    0 ≤ entropy γ v - entropy γ u →
    Reach γ L (A*(L*(1+(entropy γ v - entropy γ u)/ρ^3))) p ρ (const u) v

theorem reach_budget_mono {γ L T ρ r : ℝ} {p q : State} {f : Profile}
    (h : Reach γ L T p r f q) (hr : r ≤ ρ) : Reach γ L T p ρ f q := by
  obtain ⟨hT,hq,U,hu,hb,hi,he⟩ := h
  exact ⟨hT,hq,U,hu,budget_mono hb hr,hi,he⟩

/-- Use a fraction d of the budget for the first leg. Choosing the
entropy margin at least d⁻³ absorbs this reduction in the time bound. -/
theorem fixed_of_termination (term : TerminationTarget) (reset : ConstantControl) :
    ∀ γ : ℝ, 1 < γ → ∀ K : Set State, IsCompact K → K ⊆ {p | Physical γ p} →
      ∃ c r C A : ℝ, 0 < c ∧ 0 < r ∧ 0 < C ∧ 0 < A ∧
      ∀ p ∈ K, ∀ L ρ δ : ℝ, 0 < L → 0 < ρ → ρ ≤ r → 0 < δ → δ ≤ c*ρ →
      ∀ q : State, Physical γ q → ‖q-p‖ ≤ c*ρ → C*δ ≤ entropy γ q - entropy γ p →
      A*(L*(1+(entropy γ q - entropy γ p)/ρ^3)) ∈ FixedTimes γ L p ρ δ q := by
  intro γ hg K hK hk
  obtain ⟨c₁,r₁,A₁,B,hc₁,hr₁,hA₁,hB,free⟩ := free_uniform_of_termination term hg hK hk
  obtain ⟨c₂,r₂,A₂,hc₂,hr₂,hA₂,step⟩ := reset γ hg K hK hk
  let d := min 1 c₂
  have hd : 0 < d := lt_min one_pos hc₂
  let C := max B (d^3)⁻¹
  have hC : 0 < C := hB.trans_le (le_max_left _ _)
  refine ⟨min (c₁*d) c₂,min r₁ r₂,C,A₁+2*A₂,lt_min (mul_pos hc₁ hd) hc₂,
    lt_min hr₁ hr₂,hC,by positivity,?_⟩
  intro p hp L ρ δ hL hρ hρr hδ hδ' q hq hqp hgap
  have hΔ := (mul_pos hC hδ).trans_le hgap
  have hsmall : d*ρ ≤ ρ := mul_le_of_le_one_left hρ.le (min_le_left _ _)
  have hdata : δ ≤ c₁*(d*ρ) := by
    rw [← mul_assoc]
    exact hδ'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hρ.le)
  have htarget : ‖q-p‖ ≤ c₂*ρ :=
    hqp.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hρ.le)
  refine ⟨by positivity,?_⟩
  intro f hf
  obtain ⟨u,hu,hup,hent⟩ := free p hp L (d*ρ) δ hL (mul_pos hd hρ)
    (hsmall.trans (le_min_iff.mp hρr).1) hδ hdata f hf
  have hdist : ‖u-p‖ ≤ c₂*ρ :=
    hup.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hρ.le)
  have hentropy := hent.trans ((mul_le_mul_of_nonneg_right
    (show B ≤ C from le_max_left _ _) hδ.le).trans hgap)
  obtain ⟨hmin,hmax⟩ := abs_le.mp hentropy
  have hrem : 0 ≤ entropy γ q - entropy γ u := by linarith only [hmax]
  have hrem' : entropy γ q - entropy γ u ≤ 2*(entropy γ q - entropy γ p) := by
    linarith only [hmin]
  have hstep := step p hp L ρ hL hρ (le_min_iff.mp hρr).2 u q hu.2.1 hq hdist htarget hrem
  refine reach_wait hg hL (reach_trans hg (reach_budget_mono hu hsmall) hstep) ?_
  have h₁ : δ/(d*ρ)^3 ≤ (entropy γ q - entropy γ p)/ρ^3 := by
    rw [mul_pow, div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_right (show (d^3)⁻¹ ≤ C from le_max_right _ _) hδ.le).trans hgap
  have h₂ : 1 + (entropy γ q - entropy γ u)/ρ^3 ≤
      2*(1 + (entropy γ q - entropy γ p)/ρ^3) := by
    have h := div_le_div_of_nonneg_right hrem' (pow_pos hρ 3).le
    rw [mul_div_assoc] at h
    linarith only [h]
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl h₁) hL.le) hA₁.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hL.le) hA₂.le)) ?_
  exact le_of_eq (by ring)

end Glass
