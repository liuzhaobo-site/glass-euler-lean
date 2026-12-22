import Next.LeftVelocity

/-! §8.4. Relabel both arguments of a cut pattern. The edge ranges
are unchanged even for empty rows, and no ordering of centres is needed. -/
noncomputable section
open Set
open scoped Classical
namespace Glass.LeafTable

variable {L : ℕ}

private theorem swap_edge_range (P : CutPattern L) (π : Equiv.Perm (Fin L))
    (l : Fin L) (f : Fin L → ℝ) :
    range (fun i : {j // P (π l) (π j)} => f (π i)) =
      range (fun i : {j // P (π l) j} => f i) := by
  ext y
  constructor
  · rintro ⟨⟨i,hi⟩,rfl⟩
    exact ⟨⟨π i,hi⟩,rfl⟩
  · rintro ⟨⟨j,hj⟩,rfl⟩
    obtain ⟨i,rfl⟩ := π.surjective j
    exact ⟨⟨i,hj⟩,rfl⟩

theorem swap_leftEdge (w : ℝ) (P : CutPattern L) (X : Fin L → ℝ)
    (π : Equiv.Perm (Fin L)) (l : Fin L) :
    leftEdge w (fun i j => P (π i) (π j)) (X ∘ π) l = leftEdge w P X (π l) :=
  congrArg sInf (swap_edge_range P π l (fun i => X i - w^5))

theorem swap_rightEdge (w : ℝ) (P : CutPattern L) (X : Fin L → ℝ)
    (π : Equiv.Perm (Fin L)) (l : Fin L) :
    rightEdge w (fun i j => P (π i) (π j)) (X ∘ π) l = rightEdge w P X (π l) :=
  congrArg sSup (swap_edge_range P π l (fun i => X i + w^5))

theorem swap_blockMass (P : CutPattern L) (X : Fin L → ℝ)
    (π : Equiv.Perm (Fin L)) (l : Fin L) :
    blockMass (fun i j => P (π i) (π j)) (X ∘ π) l = blockMass P X (π l) :=
  Equiv.sum_comp π (fun j => if P (π l) j then max (X j) 0 else 0)

theorem swap_prior (w : ℝ) (P : CutPattern L) (X : Fin L → ℝ)
    (π : Equiv.Perm (Fin L)) (l : Fin L) :
    prior w (fun i j => P (π i) (π j)) (X ∘ π) l = prior w P X (π l) := by
  simp only [prior,intervalUnion,swap_leftEdge,swap_rightEdge]
  exact π.surjective.iUnion_comp (fun i =>
    Ioc (leftEdge w P X i) (min (rightEdge w P X i) (leftEdge w P X (π l))))

end Glass.LeafTable
