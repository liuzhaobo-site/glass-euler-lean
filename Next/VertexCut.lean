import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open Finset
namespace Glass

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Each vertex sends at most one edge, with zero mass denoting a sink. -/
noncomputable def inFlow (dst : ι → ι) (l : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => dst j = i), l j

theorem inFlow_sum (dst : ι → ι) (l : ι → ℝ) :
    ∑ i, inFlow dst l i = ∑ i, l i :=
  Finset.sum_fiberwise univ dst l

/-- The mass arriving at or leaving any vertex is bounded by the total
positive production. Equal times and arbitrary zero-mass edges are allowed. -/
theorem vertex_cut (dst : ι → ι) (l t : ι → ℝ) (hl : ∀ i, 0 ≤ l i)
    (ht : ∀ i, 0 < l i → t i < t (dst i)) (i : ι) :
    let R := ∑ j, max (l j - inFlow dst l j) 0
    inFlow dst l i ≤ R ∧ l i ≤ R := by
  let S := univ.filter (fun j => t j < t i)
  have hi : i ∉ S := by simp [S]
  -- All positive edges arriving in S or at i must start in S.
  have hcut : (∑ j ∈ insert i S, inFlow dst l j) ≤ ∑ j ∈ S, l j := by
    unfold inFlow
    rw [sum_fiberwise_eq_sum_filter, sum_filter]
    unfold S
    rw [sum_filter]
    refine sum_le_sum fun j _ => ?_
    by_cases he : t j < t i
    · rw [ite_eq_left he]
      split
      · exact le_rfl
      · exact hl j
    rw [ite_eq_right he]
    split
    · next hm =>
        refine le_of_not_gt fun hp => he ((ht j hp).trans_le ?_)
        rcases mem_insert.mp hm with h|h
        · exact (congrArg t h).le
        · exact (mem_filter.mp h).2.le
    · exact le_rfl
  have hb : (∑ j ∈ S, (l j - inFlow dst l j)) ≤
      ∑ j ∈ S, max (l j - inFlow dst l j) 0 :=
    sum_le_sum fun _ _ => le_max_left _ _
  have hR : (∑ j ∈ insert i S, max (l j - inFlow dst l j) 0) ≤
      ∑ j, max (l j - inFlow dst l j) 0 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_right _ _)
  rw [sum_insert hi] at hcut hR
  rw [sum_sub_distrib] at hb
  dsimp only
  constructor
  · linarith only [hcut,hb,hR,le_max_right (l i - inFlow dst l i) 0]
  · linarith only [hcut,hb,hR,le_max_left (l i - inFlow dst l i) 0]

end Glass
