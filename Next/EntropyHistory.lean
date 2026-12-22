import Next.EntropySlab

open Set MeasureTheory
namespace Glass

/-- Variable numbers of fronts and no convention at event locations. -/
theorem entropy_history (γ : ℝ) (N : ℕ) (m : ℕ → ℕ)
    (x y : ∀ k, Fin (m k) → ℝ) (f : ∀ k, Fin (m k) → SliceFront)
    (S : ℕ → ℝ → ℝ)
    (hm : ∀ k < N, ∀ i, (f k i).Moves (x k i) (y k i))
    (h₀ : ∀ k < N, S k =ᵐ[volume] entropyTail γ (x k) (f k))
    (h₁ : ∀ k < N, S (k+1) =ᵐ[volume] entropyTail γ (y k) (f k)) :
    ∀ᵐ z ∂(volume : Measure ℝ), S N z - S 0 z =
      (∑ k ∈ Finset.range N, ∑ i, (Ico (min (x k i) (y k i)) (max (x k i) (y k i))).indicator
        (fun _ => jump γ (f k i).shockMass) z) +
      ∑ k ∈ Finset.range N, auxiliaryGain (fun i => (f k i).errorS) (x k) (y k) z := by
  have h : ∀ᵐ z ∂(volume : Measure ℝ), ∀ k, k < N → S (k+1) z - S k z =
      (∑ i, (Ico (min (x k i) (y k i)) (max (x k i) (y k i))).indicator
        (fun _ => jump γ (f k i).shockMass) z) +
      auxiliaryGain (fun i => (f k i).errorS) (x k) (y k) z := by
    refine ae_all_iff.mpr fun k => ?_
    by_cases hk : k < N
    · filter_upwards [h₀ k hk,h₁ k hk,entropy_slab γ (x k) (y k) (f k) (hm k hk)]
        with z hx hy he
      intro _
      rw [hx,hy,he]
    exact ae_of_all _ fun _ hlt => (hk hlt).elim
  filter_upwards [h] with z hz
  rw [← Finset.sum_range_sub (fun k => S k z) N,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k hk => hz k (Finset.mem_range.mp hk)

end Glass

