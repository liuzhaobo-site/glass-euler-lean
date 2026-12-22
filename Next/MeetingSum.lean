import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

open Finset
namespace Glass

/-- Charge each ordered pair of labels at most once. At least one member
is moving, and the two possible orientations give the factor two. -/
theorem meeting_sum {ι : Type*} [DecidableEq ι] (N : ℕ) (L R : ℕ → Finset ι)
    (w : ι → ℝ) (M V : Finset ι) (hw : ∀ i, 0 ≤ w i)
    (hsub : ∀ n < N, ∀ i ∈ L n, ∀ j ∈ R n, i ∈ V ∧ j ∈ V ∧ (i ∈ M ∨ j ∈ M))
    (honce : ∀ a < N, ∀ b < N, a < b → ∀ i ∈ L a, ∀ j ∈ R a, i ∈ L b → j ∈ R b → False) :
    (∑ n ∈ Finset.range N, (∑ i ∈ L n, w i) * (∑ j ∈ R n, w j)) ≤
      2 * (∑ i ∈ M, w i) * (∑ j ∈ V, w j) := by
  let pairs (n : ℕ) := L n ×ˢ R n
  let W (z : ι × ι) := w z.1 * w z.2
  have hW (z : ι × ι) : 0 ≤ W z := mul_nonneg (hw _) (hw _)
  have hprod (A B : Finset ι) :
      (∑ z ∈ A ×ˢ B, W z) = (∑ i ∈ A, w i) * (∑ j ∈ B, w j) := by
    rw [sum_product,sum_mul_sum]
  have hd : Set.PairwiseDisjoint (↑(range N)) pairs := by
    intro a ha b hb hab
    refine disjoint_left.mpr fun ⟨i,j⟩ h₁ h₂ => ?_
    obtain ⟨hi,hj⟩ := mem_product.mp h₁
    obtain ⟨hi',hj'⟩ := mem_product.mp h₂
    rcases lt_or_gt_of_ne hab with h|h
    · exact honce a (mem_range.mp ha) b (mem_range.mp hb) h i hi j hj hi' hj'
    · exact honce b (mem_range.mp hb) a (mem_range.mp ha) h i hi' j hj' hi hj
  have hs : (range N).biUnion pairs ⊆ (M ×ˢ V) ∪ (V ×ˢ M) := by
    rintro ⟨i,j⟩ hz
    obtain ⟨n,hn,hij⟩ := mem_biUnion.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    obtain ⟨hi',hj',hm⟩ := hsub n (mem_range.mp hn) i hi j hj
    exact mem_union.mpr (hm.imp (fun h => mem_product.mpr ⟨h,hj'⟩)
      (fun h => mem_product.mpr ⟨hi',h⟩))
  calc
    _ = ∑ z ∈ (range N).biUnion pairs, W z := by
      rw [sum_biUnion hd]
      exact sum_congr rfl fun n _ => (hprod (L n) (R n)).symm
    _ ≤ ∑ z ∈ (M ×ˢ V) ∪ (V ×ˢ M), W z :=
      sum_le_sum_of_subset_of_nonneg hs fun z _ _ => hW z
    _ ≤ (∑ z ∈ M ×ˢ V, W z) + (∑ z ∈ V ×ˢ M, W z) := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun z _ => hW z)
    _ = _ := by rw [hprod,hprod,mul_comm (∑ j ∈ V, w j),← two_mul,← mul_assoc]

end Glass
