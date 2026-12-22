import Next.SlabTest

open Set MeasureTheory
namespace Glass

/-- The common section values cancel at every interior time, leaving
only the elapsed time times the loss rate. -/
theorem slab_telescope {L T : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : IntegrableOn F (strip L T)) (N : ℕ) (t : ℕ → ℝ)
    (ht : MonotoneOn t (Iic N)) (h₀ : t 0 = 0) (hT : t N = T)
    (W : ℝ → ℝ) (D : ℝ) (hw : W 0 = 0) (hw' : W T = 0)
    (hb : ∀ k < N, W (t (k+1)) - W (t k) - D*(t (k+1)-t k) ≤
      ∫ z in Ioo (t k) (t (k+1)) ×ˢ Ioo (0:ℝ) L, F z) :
    -(D*T) ≤ ∫ z in strip L T, F z := by
  rw [slab_integral_sum hF N t ht h₀ hT]
  have he : (∑ k ∈ Finset.range N,
      (W (t (k+1)) - W (t k) - D*(t (k+1)-t k))) = -(D*T) := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => W (t k)),
      ← Finset.mul_sum, Finset.sum_range_sub, h₀, hT, hw, hw', sub_zero, sub_zero, zero_sub]
  rw [← he]
  exact Finset.sum_le_sum fun k hk => hb k (Finset.mem_range.mp hk)

end Glass
