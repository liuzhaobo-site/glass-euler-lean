import Paper.Defs.Gas
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.Normed.Module.Basic

/-! §9.2. At a fixed time and cell, select a generation and bound the
part of the correction outside the half-bracket ball. The index n is
the fallback cost index, with no designated crossing of its own. -/
open Real
namespace Glass

variable {n : ℕ} {y ω : ℝ}

theorem first_unpaid (hn : 1 ≤ n) (D : ℕ → ℝ) (y ω : ℝ) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧
      (∀ k, 1 ≤ k → k < j → y-ω ≤ D k) ∧ (j < n → D j < y-ω) := by
  classical
  have h : ∃ j : ℕ, 1 ≤ j ∧ (j = n ∨ D j < y-ω) := ⟨n, hn, Or.inl rfl⟩
  obtain ⟨hl,hr⟩ := Nat.find_spec h
  refine ⟨Nat.find h, hl, Nat.find_min' h ⟨hn, Or.inl rfl⟩, ?_, ?_⟩
  · intro k hk hkj
    exact le_of_not_gt (fun hd => Nat.find_min h hkj ⟨hk,Or.inr hd⟩)
  · intro hj
    exact hr.resolve_left hj.ne

/-- The maximum defining W (k+1) has no location restriction for k = 0.
For the selected j, the test is at generation j-1, not j. -/
theorem first_unpaid_cost (hn : 1 ≤ n) (D W : ℕ → ℝ) {F : ℝ}
    (hcost : ∀ k, k < n → (k = 0 ∨ y-ω ≤ D k) → ω * F ≤ W (k+1)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧
      (∀ k, 1 ≤ k → k < j → y-ω ≤ D k) ∧ (j < n → D j < y-ω) ∧
      ω * F ≤ W j := by
  obtain ⟨j,hl,hu,hprev,hnext⟩ := first_unpaid hn D y ω
  refine ⟨j,hl,hu,hprev,hnext,?_⟩
  have he : j-1 = 0 ∨ y-ω ≤ D (j-1) := by
    by_cases hz : j-1 = 0
    · exact Or.inl hz
    · exact Or.inr (hprev _ (by omega) (by omega))
  simpa only [Nat.sub_add_cancel hl] using hcost (j-1) (by omega) he

variable {a c c₀ C qₗ qᵣ W : ℝ}

/-- The threshold depends only on the coefficients, not on the mesh or
number of generations. No cancellation by W or qₗ is needed. -/
theorem unpaid_coefficient (ha : 0 < a) (hc : 0 < c) (hC : 0 < C)
    (h₀ : 0 < c₀) (hsmall : c₀ ≤ (a*c/(2*C))^2) :
    2*C ≤ a*c/√c₀ := by
  have ht := Real.sqrt_le_iff.mpr ⟨(by positivity : 0 ≤ a*c/(2*C)), hsmall⟩
  rw [le_div_iff₀ (sqrt_pos.mpr h₀), mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < 2*C)).mp ht

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d bracket : E}

theorem unpaid_no_projection (ha : 0 < a) (hc : 0 < c) (hC : 0 < C)
    (h₀ : 0 < c₀) (hsmall : c₀ ≤ (a*c/(2*C))^2)
    (hω : 0 < ω) (hW : 0 ≤ W) (hl : 0 ≤ qₗ)
    (hd : ‖d‖ ≤ C*W/ω) (hr : c*W/(√c₀*ω) ≤ qᵣ)
    (hb : a*qₗ*qᵣ ≤ ‖bracket‖) :
    ‖qₗ • d‖ ≤ ‖bracket‖/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), norm_smul, Real.norm_of_nonneg hl]
  calc
    _ ≤ qₗ * (C*W/ω) * 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hl) (by norm_num)
    _ = qₗ * (2*C * (W/ω)) := by ring
    _ ≤ qₗ * (a*c/√c₀ * (W/ω)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (unpaid_coefficient ha hc hC h₀ hsmall)
        (div_nonneg hW hω.le)) hl
    _ = a*qₗ * (c*W/(√c₀*ω)) := by ring
    _ ≤ a*qₗ*qᵣ := mul_le_mul_of_nonneg_left hr (mul_nonneg ha.le hl)
    _ ≤ _ := hb

/-- At the time under consideration, F is the nonnegative cut cost sampled
by the maxima defining the weights. Only W n is needed to bound the excess. -/
theorem first_unpaid_projection (hn : 1 ≤ n) (D W : ℕ → ℝ) {F : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hC : 0 < C)
    (h₀ : 0 < c₀) (hsmall : c₀ ≤ (a*c/(2*C))^2)
    (hω : 0 < ω) (hW : ∀ j, 1 ≤ j → j ≤ n → 0 ≤ W j) (hl : 0 ≤ qₗ)
    (hcost : ∀ k, k < n → (k = 0 ∨ y-ω ≤ D k) → ω * F ≤ W (k+1))
    (hd : ‖d‖ ≤ C*F)
    (hr : ∀ j, 1 ≤ j → j < n → D j < y-ω → c*W j/(√c₀*ω) ≤ qᵣ)
    (hb : a*qₗ*qᵣ ≤ ‖bracket‖) :
    (∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧
      (∀ k, 1 ≤ k → k < j → y-ω ≤ D k) ∧ (j < n → D j < y-ω) ∧
      ‖d‖ ≤ C*W j/ω ∧ (j < n → ‖qₗ • d‖ ≤ ‖bracket‖/2)) ∧
    max (‖qₗ • d‖ - ‖bracket‖/2) 0 ≤ C*qₗ*W n/ω := by
  obtain ⟨j,hj,hu,hprev,hnext,hjW⟩ := first_unpaid_cost hn D W hcost
  have he : ‖d‖ ≤ C*W j/ω := by
    rw [mul_div_assoc]
    exact hd.trans (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hω).mpr ((mul_comm F ω).trans_le hjW)) hC.le)
  have hp : j < n → ‖qₗ • d‖ ≤ ‖bracket‖/2 := fun h =>
    unpaid_no_projection ha hc hC h₀ hsmall hω (hW j hj hu) hl he
      (hr j hj h (hnext h)) hb
  have hz : 0 ≤ C*qₗ*W n/ω :=
    div_nonneg (mul_nonneg (mul_nonneg hC.le hl) (hW n hn le_rfl)) hω.le
  refine ⟨⟨j,hj,hu,hprev,hnext,he,hp⟩,max_le ?_ hz⟩
  rcases hu.eq_or_lt with h | h
  · subst j
    apply (sub_le_self _ (div_nonneg (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2))).trans
    rw [norm_smul,Real.norm_of_nonneg hl]
    exact (mul_le_mul_of_nonneg_left he hl).trans_eq (by ring)
  · exact (sub_nonpos.mpr (hp h)).trans hz

end Glass
