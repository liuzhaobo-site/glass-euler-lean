import Next.LinkGraph

namespace Glass.EntropyRows

/-- The extra node for a stopping edge cannot have a positive birth.
At each ordinary node the incoming mass is the sum over its predecessors. -/
theorem link_births (P : EntropyRows) (next : P.Edge → Option P.Edge)
    (h : P.Linked next) (d : Bool) :
    (P.linkGraph next h d).births = P.linkBirths next d := by
  let G := P.linkGraph next h d
  have hi (i : P.Edge) : inFlow G.dst G.l (.inl i) =
      ∑ j ∈ Finset.univ.filter (fun j : P.Edge => next j = some i), P.linkMass d j := by
    rw [inFlow, Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_filter]
    simp only [G, linkGraph, Sum.elim_inr, Sum.elim_inl, ite_self, Finset.sum_const_zero,
      add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases he : next j <;> simp [linkDst, he]
  have hz (i : P.Edge) : max (G.l (.inr i) - inFlow G.dst G.l (.inr i)) 0 = 0 := by
    apply max_eq_right
    apply sub_nonpos.mpr
    exact Finset.sum_nonneg fun j _ => G.nonneg j
  change G.births = _
  rw [ShockGraph.births, Fintype.sum_sum_type, linkBirths]
  simp only [hz, Finset.sum_const_zero, add_zero, hi]
  rfl

end Glass.EntropyRows
