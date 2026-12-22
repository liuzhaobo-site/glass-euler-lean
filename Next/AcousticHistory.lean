import Next.SlabMotion

open Set MeasureTheory
namespace Glass

/-- Adjacent slabs need only agree almost everywhere at their common time.
The number of labels may change there. Telescoping differences also handles
the empty history without any measurability hypothesis on its only slice. -/
theorem acoustic_history {γ : ℝ} (hg : 1 < γ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ) (t : ℕ → ℝ) (m : ℕ → ℕ)
      (x y : ∀ k, Fin (m k) → ℝ) (f : ∀ k, Fin (m k) → SliceFront)
      (u : ℕ → ℝ → EuclideanSpace ℝ (Fin 2)) {A V S : ℝ},
    MonotoneOn t (Iic N) → 0 ≤ A → 0 ≤ V → V ≤ 1 → 0 ≤ S →
    (∀ k < N, (∀ i, (f k i).Small γ V) ∧
      (∑ i, (|(f k i).left|+|(f k i).right|)) ≤ A ∧
      (∑ i, (f k i).extra) ≤ A ∧
      (∀ i, |x k i - y k i| ≤ S*(t (k+1)-t k)) ∧
      u k =ᵐ[dx 1] acousticSlice γ (x k) (f k) ∧
      u (k+1) =ᵐ[dx 1] acousticSlice γ (y k) (f k)) →
    (∫ z, ‖u N z - u 0 z‖ ∂dx 1) ≤ D*A*S*(t N-t 0) := by
  obtain ⟨D,hD,H⟩ := acoustic_motion hg
  refine ⟨D,hD,?_⟩
  intro N t m x y f u A V S ht hA hV hv hS h
  let F := fun k z => u k z - u (k+1) z
  have step (k) (hk : k ∈ Finset.range N) : Integrable (F k) (dx 1) ∧
      (∫ z, ‖F k z‖ ∂dx 1) ≤ D*A*S*(t (k+1)-t k) := by
    have hkn := Finset.mem_range.mp hk
    obtain ⟨hs,hb,he,hd,hx,hy⟩ := h k hkn
    have dt : 0 ≤ t (k+1)-t k :=
      sub_nonneg.mpr (ht hkn.le (Nat.succ_le_of_lt hkn) (Nat.le_succ k))
    have hF : F k =ᵐ[dx 1] acousticSlice γ (x k) (f k) - acousticSlice γ (y k) (f k) :=
      hx.sub hy
    refine ⟨((acoustic_integrable γ (x k) (f k)).sub
      (acoustic_integrable γ (y k) (f k))).congr hF.symm,?_⟩
    rw [mul_assoc (D*A)]
    refine le_trans (le_of_eq (integral_congr_ae ?_))
      (H (x k) (y k) (f k) hA hV hv (mul_nonneg hS dt) hs hb he hd)
    filter_upwards [hF] with z hz
    exact congrArg norm hz
  have hsum (z : ℝ) : (∑ k ∈ Finset.range N, F k z) = u 0 z - u N z :=
    Finset.sum_range_sub' (fun k => u k z) N
  have hi := (integrable_finsetSum (Finset.range N) (fun k hk => (step k hk).1)).norm
  have hj (k) (hk : k ∈ Finset.range N) := (step k hk).1.norm
  have hnorm : (fun z => ‖u N z - u 0 z‖) = fun z => ‖∑ k ∈ Finset.range N, F k z‖ := by
    funext z
    rw [hsum, norm_sub_rev]
  rw [hnorm]
  refine (integral_mono hi (integrable_finsetSum _ hj) (fun _ => norm_sum_le _ _)).trans ?_
  rw [integral_finsetSum _ hj, ← Finset.sum_range_sub t N, Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk => (step k hk).2

end Glass
