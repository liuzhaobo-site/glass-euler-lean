import Next.BranchTotal
import Next.TrialLabels
import Paper.Sections.DyadicHit

/-! §§8.4, 9. The initial bounds for the branch ODE use only the slot
budgets and the finite label sets. No trajectory or fixed point is needed. -/

noncomputable section
open Set Metric
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b M B : ℝ} {N n : ℕ} {σ : Order H N n}

theorem mass_sum (z : Input H N n) :
    (∑ l, mass H N n z l) = (∑ j, ∑ i, z.2 j i) + ∑ q, z.1.2 q := by
  rw [← Equiv.sum_comp (index H N n), Fintype.sum_sum_type]
  simp only [mass, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  rw [Fintype.sum_prod_type, Equiv.sum_comp (compEquiv H N n)]

theorem leftBalance_sum (hb : 0 ≤ b) (p : Branch c b σ) :
    (∑ l, leftBalance σ p l) ≤ 3 * generationMass c b 0 := by
  have ht : (∑ j : Fin (n+1), generationMass c b j.val) ≤ 2 * generationMass c b 0 := by
    rw [Fin.sum_univ_eq_sum_range (generationMass c b)]
    simpa only [zero_add] using generation_tail (c := c) hb 0 (n+1)
  have hz := p.val.2.property
  unfold leftBalance
  rw [Equiv.sum_comp σ, mass_sum]
  exact (add_le_add ((Finset.sum_le_sum fun j _ => (hz.2 j).2).trans ht)
    hz.1.2.2).trans_eq (by ring)

theorem initial_total_budget (hb : 0 ≤ b) (p : Branch c b σ) :
    positiveTotal (initialState γ σ p).2.1 ≤ 3 * generationMass c b 0 + 8*b := by
  have he (l) : max ((initialState γ σ p).2.1 l) 0 = (initialState γ σ p).2.1 l :=
    max_eq_left (initialState_pos hb σ p l)
  simp only [positiveTotal, he]
  simp only [initialState, rightBalance, Labels, TrialLabels, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero]
  exact add_le_add (leftBalance_sum hb p) (DyadicLabel.sum_mass N n hb)

theorem initial_total (hb : b ∈ Icc (0:ℝ) 1) (hc : c ≤ 1) (p : Branch c b σ) :
    positiveTotal (initialState γ σ p).2.1 ≤ 11*b := by
  have h₀ : generationMass c b 0 ≤ b := by
    rw [generationMass, pow_zero, div_one]
    exact (mul_le_of_le_one_left (pow_nonneg hb.1 _) (Real.sqrt_le_one.mpr hc)).trans
      (pow_le_of_le_one hb.1 hb.2 (by decide))
  exact (initial_total_budget hb.1 p).trans (by linarith only [h₀])

theorem initial_centres_le (hH : 512 ≤ H) (p : Branch c b σ) :
    ‖(initialState γ σ p).1‖ ≤ 2*H := by
  have h₀ : 0 ≤ 2*H := by linarith
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg h₀, pi_norm_le_iff_of_nonneg h₀]
  constructor
  · intro l
    rw [Real.norm_eq_abs, abs_le]
    have hz := p.val.2.property.1.1
    change -(2*H) ≤ p.val.2.val.1.1 (σ l) ∧ p.val.2.val.1.1 (σ l) ≤ 2*H
    rw [← neg_mul]
    exact ⟨hz.1 (σ l), hz.2 (σ l)⟩
  · intro i
    change ‖rightStart H N n i‖ ≤ 2*H
    rw [Real.norm_eq_abs, abs_le]
    rcases i with a | ⟨j,r⟩
    · obtain ⟨y,hy,he⟩ := DyadicLabel.start_site H a
      obtain ⟨hl,hu⟩ := abs_le.mp (dyadic_offset H (DyadicLabel.level a).val hy)
      rw [rightStart, Sum.elim_inl, he]
      constructor <;> linarith only [hH, hy.1, hy.2, hl, hu]
    · have hN : 0 < N := by have := r.isLt; omega
      have ht := launchTime_mem (mesh_width_pos 0 hN) j
      have hy := launchCenter_mem r
      change -(2*H) ≤ launchCenter N r + launchTime j ∧ launchCenter N r + launchTime j ≤ 2*H
      constructor <;> linarith only [hH, hy.1, hy.2, ht.1, ht.2]

theorem initial_bounds (hH : 512 ≤ H) (hb : b ∈ Icc (0:ℝ) 1) (hc : c ≤ 1)
    (hM : 2*H < M) (hB : 11*b < B) (p : Branch c b σ) :
    (initialState γ σ p).1 ∈ ball 0 M ∧ positiveTotal (initialState γ σ p).2.1 < B := by
  rw [mem_ball, dist_zero_right]
  exact ⟨(initial_centres_le hH p).trans_lt hM, (initial_total hb hc p).trans_lt hB⟩

end Glass.LeafTable
