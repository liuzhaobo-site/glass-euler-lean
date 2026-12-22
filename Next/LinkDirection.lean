import Next.LinkGraph

namespace Glass.EntropyRows

theorem link_end (P : EntropyRows) (next : P.Edge → Option P.Edge)
    (h : P.Linked next) (d : Bool) (i : P.Edge) :
    (P.linkGraph next h d).x ((P.linkGraph next h d).dst (.inl i)) = P.endX i := by
  cases he : next i with
  | none => simp [linkGraph,linkDst,he]
  | some j => simpa [linkGraph,linkDst,he] using (h i j he).2.symm

theorem link_direction (P : EntropyRows) (next : P.Edge → Option P.Edge)
    (h : P.Linked next) {γ T W B : ℝ} (hp : P.Valid γ T W B) (d : Bool) :
    let G := P.linkGraph next h d
    ∀ i, 0 < G.l i → if d then G.x i ≤ G.x (G.dst i) else G.x (G.dst i) ≤ G.x i := by
  intro G
  rintro (i|i) hi
  · change 0 < P.linkMass d i at hi
    unfold G
    rw [link_end]
    have hm := hp.2.2.1 i.1.val i.1.isLt i.2
    simp only [linkMass,directed,strength] at hi
    simp only [linkGraph,Sum.elim_inl,startX,endX]
    cases he : P.f i.1.val i.2 with
    | auxiliary => simp [he,SliceFront.shockMass] at hi
    | wave u k σ =>
      fin_cases k <;> cases d <;>
        simp [he,SliceFront.shockMass,SliceFront.Moves] at hi hm ⊢ <;> exact hm
  · exact (lt_irrefl _ hi).elim

end Glass.EntropyRows
