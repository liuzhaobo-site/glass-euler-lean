import Next.MeanBounds
import Next.TraceThreshold

open Real Set
namespace Glass.ForwardGrid

variable {γ b c R C D A B : ℝ} {n j : ℕ} {G : ForwardGrid n c b} {a : G.Input}
  {f : ℝ → ℝ × ℝ} {g : ℝ → ℝ}

theorem first_cell_bounds (hn : 0 < n) (hg' : BoundedVariationOn g (Ioo 0 1))
    (hu : G.u a.x = midSamples n f) (ho : G.out a.x = midSamples n g)
    (h₁ : ∀ x ∈ Ioo (0:ℝ) 1, ‖f x‖ ≤ A)
    (h₂ : ∀ x ∈ Ioo (0:ℝ) 1, |g x - (entropy γ (reference γ) + jump γ b)| ≤ B) :
    ‖G.u a.x 0‖ ≤ A ∧
      |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ B := by
  have hN : 2 ≤ n+1 := by omega
  rw [hu,ho]
  refine ⟨midMean_norm_bound hN (Nat.succ_pos _) h₁,?_⟩
  rw [← Real.norm_eq_abs]
  exact midMean_dist_bound hN (Nat.succ_pos _) hg' (by simpa only [Real.norm_eq_abs] using h₂)

theorem Ready.strength_control (h : G.Ready R a) (he : G.Estimates γ C D j)
    (hg : 1 < γ) (hn : 0 < n) (hr : 0 ≤ R)
    (hg' : BoundedVariationOn g (Ioo 0 1))
    (hu : G.u a.x = midSamples n f) (ho : G.out a.x = midSamples n g)
    (h₁ : ∀ x ∈ Ioo (0:ℝ) 1, ‖f x‖ ≤ A)
    (h₂ : ∀ x ∈ Ioo (0:ℝ) 1, |g x - (entropy γ (reference γ) + jump γ b)| ≤ B)
    (x : ℝ) : |fixedStrength hg b (middleInterp (G.u a.x) x).1 (a.S x-a.z) - b| ≤
      (1-alpha γ)/beta γ * (A+C*c^5*b^7) + (2*(R*b^6)+B) := by
  obtain ⟨h₃,h₄⟩ := first_cell_bounds hn hg' hu ho h₁ h₂
  obtain ⟨h₅,h₆⟩ := h.bounds he hn hr x
  have h₇ := div_nonneg (show 0 ≤ 1-alpha γ by linarith [(alpha_bounds hg).2]) (beta_pos hg).le
  exact (strength_error hg _ _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_left (h₅.trans (add_le_add h₃ le_rfl)) h₇)
    (h₆.trans (add_le_add le_rfl h₄)))

end Glass.ForwardGrid
