import Next.LinkGraph

namespace Glass

/-- Every inherited label is charged to at least one predecessor.
Multiple predecessor occurrences only increase the available mass. -/
theorem pred_mass {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (E : ι → Finset α) (w : α → ℝ) (next : ι → Option ι)
    (born : α → ℕ) (rank : ι → ℕ) (hw : ∀ a, 0 ≤ w a)
    (hp : ∀ i, ∀ a ∈ E i, born a ≠ rank i → ∃ j, next j = some i ∧ a ∈ E j)
    (i : ι) :
    max ((∑ a ∈ E i, w a) -
      ∑ j ∈ Finset.univ.filter (fun j => next j = some i), ∑ a ∈ E j, w a) 0 ≤
      ∑ a ∈ (E i).filter (fun a => born a = rank i), w a := by
  let A := (E i).filter fun a => born a ≠ rank i
  let J := Finset.univ.filter fun j => next j = some i
  let F := fun (a : α) (j : ι) => if a ∈ E j then w a else 0
  have hA : (∑ a ∈ A, w a) ≤ ∑ a ∈ A, ∑ j ∈ J, F a j := by
    refine Finset.sum_le_sum fun a ha => ?_
    obtain ⟨ha,hn⟩ := Finset.mem_filter.mp ha
    obtain ⟨j,hj,he⟩ := hp i a ha hn
    have hj' : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    have hF (k) (_ : k ∈ J) : 0 ≤ F a k := ite_nonneg (hw a) le_rfl
    simpa only [F, ite_eq_left he] using Finset.single_le_sum hF hj'
  rw [Finset.sum_comm] at hA
  have hJ : (∑ a ∈ A, w a) ≤ ∑ j ∈ J, ∑ a ∈ E j, w a := by
    refine hA.trans (Finset.sum_le_sum fun j _ => ?_)
    unfold F
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ ha => (Finset.mem_filter.mp ha).2) (fun a _ _ => hw a)
  refine max_le (sub_le_iff_le_add.mpr ?_) (Finset.sum_nonneg fun a _ => hw a)
  exact ((E i).sum_filter_add_sum_filter_not (fun a => born a = rank i) w).symm.trans_le
    (add_le_add le_rfl hJ)

end Glass
