import Next.LabelSpace
import Next.Advance
import Mathlib.Tactic.Positivity

open Set
namespace Glass.Tilt
variable {h A C : ℝ}

theorem label_integral {s : Set Labels} (hs : IsClosed s) (hne : s.Nonempty)
    (U : Bool → ℝ → ℝ × ℝ) (hu : ∀ i, Continuous (U i))
    (hu' : ∃ B : ℝ, ∀ i x, ‖U i x‖ ≤ B)
    (F : Labels → Bool → ℝ × ℝ → ℝ × ℝ)
    (hf : ∀ X ∈ s, ∀ i, Continuous (F X i))
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hh : 0 ≤ h) (hsmall : C*h ≤ 1/2)
    (hb : ∀ X ∈ s, ∀ i p, ‖F X i p‖ ≤ A)
    (hl : ∀ X ∈ s, ∀ Y ∈ s, ∀ i p, dist (F X i p) (F Y i p) ≤ C * dist X Y)
    (hm : ∀ X ∈ s, ∀ Y : Labels,
      (∀ i (p : ℝ × ℝ), Y i p = U i p.2 + advance h (F X i) p) → Y ∈ s) :
    ∃ X ∈ s, ∀ i (p : ℝ × ℝ), X i p = U i p.2 + advance h (F X i) p := by
  obtain ⟨B,hB⟩ := hu'
  let f (X : s) (i : Bool) (p : ℝ × ℝ) := U i p.2 + advance h (F X.val i) p
  have hfc (X : s) (i : Bool) : Continuous (f X i) :=
    ((hu i).comp continuous_snd).add (advance_cont h (hf _ X.property i))
  have hbound (X : s) i p : ‖f X i p‖ ≤ B+A*h :=
    (norm_add_le _ _).trans (add_le_add (hB i p.2)
      (advance_size hh ha (hb _ X.property i) p))
  let P : s → Labels := fun X i =>
    BoundedContinuousFunction.mkOfBound ⟨f X i,hfc X i⟩ ((B+A*h)+(B+A*h))
      (fun p q => by
        change dist (f X i p) (f X i q) ≤ _
        rw [dist_eq_norm_sub]
        exact (norm_sub_le _ _).trans (add_le_add (hbound _ _ _) (hbound _ _ _)))
  have hm' (X : s) : P X ∈ s := hm X.val X.property (P X) (fun i p => rfl)
  have hc' (X Y : s) i z : dist (P X i z) (P Y i z) ≤ 1/2 * dist X.val Y.val := by
    change dist (U i z.2 + advance h (F X.val i) z)
      (U i z.2 + advance h (F Y.val i) z) ≤ _
    rw [dist_add_left]
    refine (advance_dist hh (mul_nonneg hc dist_nonneg)
      (hf _ X.property i) (hf _ Y.property i) z.1 z.2 z.2
      (fun t => hl _ X.property _ Y.property i (t,z.2))).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hsmall dist_nonneg
  obtain ⟨X,hX⟩ := labels_fixed hs hne P hm' hc'
  refine ⟨X.val,X.property,fun i p => ?_⟩
  exact congrArg (fun Z : Labels => Z i p) hX.symm

end Glass.Tilt
