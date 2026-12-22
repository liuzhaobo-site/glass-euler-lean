import Next.TailVariation
import Mathlib.Topology.Order.LeftRightNhds

/-! Equality of cumulative sums preserves the signed mass at every
selected set of positions, including sets with many components. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Glass.Evolution12.Run.Graph
variable {ι ν : Type} [Fintype ι] [Fintype ν]

private theorem left_limit (x w : ι → ℝ) (z : ℝ) :
    ∀ᶠ t in 𝓝[<] z, leftTailSum x w z - leftTailSum x w t =
      ∑ i, if x i = z then w i else 0 := by
  have h₀ : ∀ᶠ t in 𝓝[<] z, ∀ i ∈ Finset.univ, x i < z → x i < t := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    by_cases h : x i < z
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with t ht
      exact fun _ => ht
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [self_mem_nhdsWithin,h₀] with t ht h
  change t < z at ht
  unfold leftTailSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases lt_trichotomy (x i) z with h₁|h₁|h₁
  · simp [h₁.le,(h i hi h₁).le,h₁.ne]
  · simp [h₁,ht.not_ge]
  · simp [h₁.not_ge,(ht.trans h₁).not_ge,h₁.ne']

private theorem group_atoms (x w : ι → ℝ) (u : Finset ℝ) (hu : ∀ i, x i ∈ u)
    (P : ℝ → Prop) [DecidablePred P] :
    (∑ i, if P (x i) then w i else 0) =
      ∑ z ∈ u, if P z then (∑ i, if x i = z then w i else 0) else 0 := by
  have hs (z : ℝ) :
      (if P z then (∑ i, if x i = z then w i else 0) else 0) =
        ∑ i, if x i = z then (if P (x i) then w i else 0) else 0 := by
    by_cases h : P z
    · rw [ite_eq_left h]
      exact Finset.sum_congr rfl fun i _ => by
        by_cases hx : x i = z <;> simp [hx,h]
    · rw [ite_eq_right h]
      exact (Finset.sum_eq_zero fun i _ => by
        by_cases hx : x i = z <;> simp [hx,h]).symm
  simp_rw [hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hu i]

theorem select_atoms {x w : ι → ℝ} {y v : ν → ℝ}
    (he : ∀ z, leftTailSum x w z = leftTailSum y v z)
    (P : ℝ → Prop) [DecidablePred P] :
    (∑ i, if P (x i) then w i else 0) = ∑ j, if P (y j) then v j else 0 := by
  let u := Finset.univ.image x ∪ Finset.univ.image y
  have ha (z : ℝ) : (∑ i, if x i = z then w i else 0) =
      ∑ j, if y j = z then v j else 0 := by
    obtain ⟨t,ht,ht'⟩ := ((left_limit x w z).and (left_limit y v z)).exists
    rw [← ht,← ht',he,he]
  rw [group_atoms x w u (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
    group_atoms y v u (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
  simp_rw [ha]

end Glass.Evolution12.Run.Graph
