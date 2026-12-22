import Paper.Sections.TrialGroups
import Paper.Sections.EntryBound

/-! §9.2. On a group contained in the kernel core, the ordered pair sum
of (8.6) is bounded by twice the density under the maximum in (9.2). -/
noncomputable section
open Finset
namespace Glass

theorem group_cut_density {N : ℕ} {H₀ φ : ℝ → ℝ} {Y m X : Fin N → ℝ}
    {y w t : ℝ} {a : Fin N} (hφ : IsLeafKernel φ) (hw : 0 < w)
    (hm : ∀ i, 0 ≤ m i)
    (hx : ∀ i : groupClass H₀ w Y t a, |X i.val - y| ≤ 5*w/8) :
    (∑ i : groupClass H₀ w Y t a, ∑ j : groupClass H₀ w Y t a,
      if i < j then m i.val * m j.val *
        |deriv (fun s => groupWeight H₀ w Y s i.val j.val) t| else 0) ≤
    2 * cellCostDensity (fun _ : Unit => fun _ => m) (fun _ => fun _ => X)
      (fun _ => groupWeight H₀ w Y) φ y w () t := by
  let I := groupClass H₀ w Y t a
  have hi : Set.InjOn (fun i : I => i.val) ↑(univ : Finset I) :=
    Subtype.val_injective.injOn
  let f (i j : Fin N) := m i * m j * |deriv (fun s => groupWeight H₀ w Y s i j) t|
  have hf (i j : Fin N) : 0 ≤ f i j :=
    mul_nonneg (mul_nonneg (hm i) (hm j)) (abs_nonneg _)
  have hn (i j : Fin N) : 0 ≤ 2 * (if i < j then f i j * φ ((X i-y)/w) else 0) := by
    apply mul_nonneg (by norm_num)
    split
    · exact mul_nonneg (hf i j) (hφ.nonneg _)
    exact le_rfl
  unfold cellCostDensity
  simp_rw [Finset.mul_sum]
  apply sum_le_sum_of_injOn _ hi (subset_univ _)
  · intro i _
    apply sum_le_sum_of_injOn _ hi (subset_univ _)
    · intro j _
      change (if i.val < j.val then f i.val j.val else 0) ≤
        2 * (if i.val < j.val then f i.val j.val * φ ((X i.val-y)/w) else 0)
      split
      · have hu : 1/2 ≤ φ ((X i.val-y)/w) := by
          apply hφ.lower
          obtain ⟨hl,hr⟩ := abs_le.mp (hx i)
          exact ⟨(le_div_iff₀ hw).mpr (by linarith), (div_le_iff₀ hw).mpr (by linarith)⟩
        linarith only [mul_le_mul_of_nonneg_left hu (hf i.val j.val)]
      simp
    exact fun j _ _ => hn i.val j
  exact fun i _ _ => sum_nonneg fun j _ => hn i j

end Glass
