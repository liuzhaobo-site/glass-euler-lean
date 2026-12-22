import Next.LinkGraph

namespace Glass.EntropyRows

/-- The two family graphs carry each nonstationary, nonzero shock once.
Terminal vertices and the copy in the other family have zero mass. -/
theorem link_match (P : EntropyRows) (next : P.Edge → Option P.Edge) (h : P.Linked next) :
    P.MovingMatch (P.linkGraph next h false) (P.linkGraph next h true) := by
  let A := P.linkGraph next h false
  let D := P.linkGraph next h true
  let idx : P.Edge → (P.Edge ⊕ P.Edge) ⊕ (P.Edge ⊕ P.Edge) :=
    fun i => if P.directed i then .inr (.inl i) else .inl (.inl i)
  have inj : Function.Injective idx := by
    have H : Function.LeftInverse (Sum.elim (Sum.elim id id) (Sum.elim id id)) idx := by
      intro i
      cases he : P.directed i <;> simp [idx, he]
    exact H.injective
  have cover : ∀ j, graphMass A D j ≠ 0 → ∃ i, idx i = j := by
    rintro ((i|i)|(i|i)) hj
    · change P.linkMass false i ≠ 0 at hj
      cases he : P.directed i
      · exact ⟨i, by simp [idx, he]⟩
      · simp [linkMass, he] at hj
    · exact (hj rfl).elim
    · change P.linkMass true i ≠ 0 at hj
      cases he : P.directed i
      · simp [linkMass, he] at hj
      · exact ⟨i, by simp [idx, he]⟩
    · exact (hj rfl).elim
  have props (i : P.Edge) : P.startX i = graphStart A D (idx i) ∧
      P.endX i = graphEnd A D (idx i) ∧ P.strength i = graphMass A D (idx i) := by
    have he : P.endX i = Sum.elim P.startX P.endX (linkDst (P := P) next (.inl i)) := by
      cases hi : next i with
      | none => simp [linkDst, hi]
      | some j => simpa [linkDst, hi] using (h i j hi).2
    cases hi : P.directed i <;>
      simp [idx, hi, graphStart, graphEnd, graphMass, A, D, linkGraph, linkMass, he]
  let F : {i // P.strength i ≠ 0 ∧ P.startX i ≠ P.endX i} →
      {j // graphMass A D j ≠ 0 ∧ graphStart A D j ≠ graphEnd A D j} :=
    fun i => ⟨idx i.val, by
      rw [← (props i.val).1, ← (props i.val).2.1, ← (props i.val).2.2]
      exact i.property⟩
  have bij : Function.Bijective F := by
    refine ⟨fun _ _ eq => Subtype.ext (inj (congrArg Subtype.val eq)), ?_⟩
    rintro ⟨j, hj⟩
    obtain ⟨i, rfl⟩ := cover j hj.1
    rw [← (props i).1, ← (props i).2.1, ← (props i).2.2] at hj
    exact ⟨⟨i, hj⟩, Subtype.ext rfl⟩
  exact ⟨Equiv.ofBijective F bij, fun i => props i.val⟩

end Glass.EntropyRows
