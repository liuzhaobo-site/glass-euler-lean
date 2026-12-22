import Next.EntropySlab

open Set MeasureTheory
namespace Glass

theorem SliceFront.errorS_le (f : SliceFront) : |f.errorS| ≤ f.extra := by
  cases f with
  | wave _ _ _ => simp [errorS, extra]
  | auxiliary e =>
    rw [errorS, extra, abs_neg, ← Real.norm_eq_abs]
    exact (norm_snd_le e.2).trans (norm_snd_le e)

private theorem auxiliary_clip {ι : Type*} [Fintype ι] (e x y : ι → ℝ) :
    auxiliaryGain e x y = auxiliaryGain e x (fun i => max (x i) (y i)) := by
  funext z
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total (x i) (y i) with h|h
  · simp only [max_eq_right h]
  · simp only [max_eq_left h, Ioc_eq_empty (not_lt.mpr h), Ioc_self]

/-- The summed auxiliary projection is controlled by the instantaneous
auxiliary budget and elapsed time, independently of the number of slabs. -/
theorem auxiliary_history (N : ℕ) (t : ℕ → ℝ) (m : ℕ → ℕ)
    (x y : ∀ k, Fin (m k) → ℝ) (f : ∀ k, Fin (m k) → SliceFront) {S B : ℝ}
    (ht : MonotoneOn t (Iic N)) (hs : 0 ≤ S)
    (hb : ∀ k < N, (∑ i, (f k i).extra) ≤ B)
    (hv : ∀ k < N, ∀ i, |x k i - y k i| ≤ S*(t (k+1)-t k)) :
    let E := fun z => ∑ k ∈ Finset.range N,
      auxiliaryGain (fun i => (f k i).errorS) (x k) (y k) z
    Integrable E (dx 1) ∧ (∫ z, |E z| ∂dx 1) ≤ S*B*(t N - t 0) := by
  intro E
  let F := fun k => auxiliaryGain (fun i => (f k i).errorS) (x k) (y k)
  have step (k) (hk : k ∈ Finset.range N) : Integrable (F k) (dx 1) ∧
      (∫ z, |F k z| ∂dx 1) ≤ S*B*(t (k+1)-t k) := by
    have hkn := Finset.mem_range.mp hk
    have dt : 0 ≤ t (k+1)-t k :=
      sub_nonneg.mpr (ht hkn.le (Nat.succ_le_of_lt hkn) (Nat.le_succ k))
    unfold F
    rw [auxiliary_clip, mul_assoc S]
    refine auxiliary_projection _ _ _ (fun _ => t k) (fun _ => t (k+1)) hs
      (fun i => le_max_left _ _) ?_ ?_
    · intro i
      rcases le_total (x k i) (y k i) with h|h
      · rw [max_eq_right h]
        simpa only [neg_sub] using (neg_le_abs (x k i - y k i)).trans (hv k hkn i)
      · rw [max_eq_left h, sub_self]
        exact mul_nonneg hs dt
    · rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ dt
      exact (Finset.sum_le_sum fun i _ => (f k i).errorS_le).trans (hb k hkn)
  have hi : Integrable E (dx 1) := integrable_finsetSum _ fun k hk => (step k hk).1
  have hj (k) (hk : k ∈ Finset.range N) := (step k hk).1.abs
  refine ⟨hi, (integral_mono hi.abs (integrable_finsetSum _ hj)
    (fun z => Finset.abs_sum_le_sum_abs _ _)).trans ?_⟩
  rw [integral_finsetSum _ hj, ← Finset.sum_range_sub t N, Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk => (step k hk).2

end Glass
