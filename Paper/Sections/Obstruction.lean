import Paper.Defs.Euler

/-! The entropy obstruction to a universal time in Theorem 2.2. -/

namespace Glass

/-- Decrease the total energy at fixed specific volume and velocity.
The perturbation is strictly inside the ball in conserved variables. -/
theorem lower_entropy_near {γ δ : ℝ} {p : State}
    (hγ : 1 < γ) (hp : Physical γ p) (hd : 0 < δ) :
    ∃ q : State, Physical γ q ∧ ‖q - p‖ < δ ∧ entropy γ q < entropy γ p ∧
      q 0 = p 0 ∧ q 1 = p 1 ∧ q 2 < p 2 := by
  have hk : 0 < (γ - 1) / p 0 := div_pos (sub_pos.mpr hγ) hp.1
  have he : 0 < p 2 - p 1 ^ 2 / 2 := pos_of_mul_pos_right hp.2 hk.le
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hd he)
  obtain ⟨htd, hte⟩ := lt_min_iff.mp ht'
  let q := triple (p 0) (p 1) (p 2 - t)
  have hq : 0 < pressure γ q := by
    change 0 < (γ - 1) / p 0 * (p 2 - t - p 1 ^ 2 / 2)
    exact mul_pos hk (by linarith only [hte])
  have hlt : pressure γ q < pressure γ p := by
    change (γ - 1) / p 0 * (p 2 - t - p 1 ^ 2 / 2) <
      (γ - 1) / p 0 * (p 2 - p 1 ^ 2 / 2)
    exact mul_lt_mul_of_pos_left (by linarith only [ht]) hk
  refine ⟨q, ⟨hp.1, hq⟩, ?_, ?_, rfl, rfl, sub_lt_self _ ht⟩
  · have hnorm : ‖q - p‖ = t := by
      apply (sq_eq_sq₀ (norm_nonneg _) ht.le).mp
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      change (p 0 - p 0) ^ 2 + (p 1 - p 1) ^ 2 + (p 2 - t - p 2) ^ 2 = t ^ 2
      ring
    exact hnorm.trans_lt htd
  · have hpγ := Real.rpow_pos_of_pos hp.1 γ
    exact Real.log_lt_log (mul_pos hq hpγ) (mul_lt_mul_of_pos_right hlt hpγ)

/-- This reduction requires only entropy monotonicity for constant
endpoints. The initial constant can be taken to be the centre itself. -/
theorem no_universal_time {γ L ρ δ : ℝ} {p : State}
    (hγ : 1 < γ) (hp : Physical γ p) (hd : 0 < δ)
    (hmono : ∀ T u v, Physical γ u → Physical γ v →
      Reach γ L T p ρ (const u) v → entropy γ u ≤ entropy γ v) :
    ¬ ∃ T : ℝ, 0 < T ∧ ∀ u v : State, Physical γ u → Physical γ v →
      ‖u - p‖ ≤ δ → ‖v - p‖ ≤ δ → Reach γ L T p ρ (const u) v := by
  obtain ⟨q, hq, hdist, hlt, _⟩ := lower_entropy_near hγ hp hd
  rintro ⟨T, _, h⟩
  exact hlt.not_ge (hmono T p q hp hq (h p q hp hq (by simpa using hd.le) hdist.le))

end Glass
