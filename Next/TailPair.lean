import Next.PairVariation
import Next.TailVariation

open Set
namespace Glass

theorem tail_pair {ι : Type*} [Fintype ι] (x q v e : ι → ℝ) {a b : ℝ}
    (hz : ∑ i, (v i-q i) = 0) (he : ∀ i, 0 ≤ e i)
    (hl : ∀ i, x i ≤ b → |v i + q i| ≤ e i)
    (hr : ∀ i, a < x i → |v i - q i| ≤ e i) :
    let f := fun y => acousticPair (leftTailSum x q y,leftTailSum x v y)
    (⨆ y ∈ Icc a b, ENNReal.ofReal ‖f y‖) + eVariationOn f (Icc a b) ≤
      ENNReal.ofReal (4 * ∑ i, e i) := by
  intro f
  have hp : leftTailSum x (fun i => v i + q i) =
      fun y => leftTailSum x v y + leftTailSum x q y := by
    funext y
    unfold leftTailSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp
  have hm : leftTailSum x (fun i => v i - q i) =
      fun y => leftTailSum x v y - leftTailSum x q y := by
    funext y
    unfold leftTailSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp
  have h₁ := left_tail_bound x (fun i => v i + q i) e (a := a) he hl
  have h₂ := right_tail_bound x (fun i => v i - q i) e (b := b) hz he hr
  rw [hp] at h₁
  rw [hm] at h₂
  let E := ∑ i, e i
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => he i
  have hE' := add_nonneg hE hE
  rw [show 4 * ∑ i, e i = (E+E)+(E+E) by unfold E; ring,
    ENNReal.ofReal_add hE' hE']
  apply add_le_add
  · refine iSup_le fun y => iSup_le fun hy => ENNReal.ofReal_le_ofReal ?_
    exact (acoustic_pair_bound _ _).trans (add_le_add (h₁.1 y hy) (h₂.1 y hy))
  · rw [ENNReal.ofReal_add hE hE]
    exact (acoustic_pair_variation (leftTailSum x q) (leftTailSum x v) _).trans
      (add_le_add h₁.2 h₂.2)

end Glass

