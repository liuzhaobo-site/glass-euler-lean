import Next.MovingGraph

namespace Glass.EntropyRows

noncomputable section

/-- Even a zero-duration right-going shock keeps its family. -/
def directed (P : EntropyRows) (i : P.Edge) : Bool :=
  match P.f i.1.val i.2 with
  | .wave _ k _ => decide (k = 2)
  | .auxiliary _ => true

def linkMass (P : EntropyRows) (d : Bool) (i : P.Edge) :=
  if P.directed i = d then P.strength i else 0

def linkDst {P : EntropyRows} (next : P.Edge → Option P.Edge) :
    P.Edge ⊕ P.Edge → P.Edge ⊕ P.Edge
  | .inl i => match next i with
    | some j => .inl j
    | none => .inr i
  | .inr i => .inr i

def Linked (P : EntropyRows) (next : P.Edge → Option P.Edge) : Prop :=
  ∀ i j, next i = some j → i.1.val < j.1.val ∧ P.endX i = P.startX j

def linkBirths (P : EntropyRows) (next : P.Edge → Option P.Edge) (d : Bool) :=
  ∑ i : P.Edge, max (P.linkMass d i -
    ∑ j ∈ Finset.univ.filter (fun j : P.Edge => next j = some i), P.linkMass d j) 0

theorem strength_nonneg (P : EntropyRows) (i : P.Edge) : 0 ≤ P.strength i := by
  unfold strength
  cases P.f i.1.val i.2 with
  | auxiliary => exact le_rfl
  | wave a k s =>
    simp only [SliceFront.shockMass]
    split
    · exact le_rfl
    · exact le_max_right _ _

def linkGraph (P : EntropyRows) (next : P.Edge → Option P.Edge) (h : P.Linked next)
    (d : Bool) : ShockGraph (P.Edge ⊕ P.Edge) where
  dst := linkDst (P := P) next
  l := Sum.elim (P.linkMass d) (fun _ => 0)
  x := Sum.elim P.startX P.endX
  t := Sum.elim (fun i => (i.1.val : ℝ)) (fun i => (i.1.val : ℝ) + 1)
  nonneg := by
    rintro (i|i)
    · simp only [Sum.elim_inl,linkMass]
      split
      · exact strength_nonneg _ _
      · exact le_rfl
    · exact le_rfl
  later := by
    rintro (i|i) hi
    · cases he : next i with
      | none => simp [linkDst,he]
      | some j =>
        simp only [linkDst,he,Sum.elim_inl]
        exact_mod_cast (h i j he).1
    · exact (lt_irrefl _ hi).elim

end
end Glass.EntropyRows
