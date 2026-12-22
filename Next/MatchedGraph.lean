import Next.EntropyRows
import Next.ProjectionBijection

namespace Glass.EntropyRows

abbrev Edge (P : EntropyRows) := Σ k : Fin P.N, Fin (P.m k.val)

noncomputable def startX (P : EntropyRows) (i : P.Edge) := P.x i.1.val i.2
noncomputable def endX (P : EntropyRows) (i : P.Edge) := P.y i.1.val i.2
noncomputable def strength (P : EntropyRows) (i : P.Edge) := (P.f i.1.val i.2).shockMass

theorem deposited_eq (P : EntropyRows) (γ z : ℝ) :
    P.deposited γ z = weightedSteps γ P.startX P.endX P.strength z := by
  unfold deposited weightedSteps
  rw [Fintype.sum_sigma,Finset.sum_range]
  rfl

variable {ι κ : Type} [Fintype ι] [Fintype κ]

noncomputable def graphStart (A : ShockGraph ι) (D : ShockGraph κ) := Sum.elim A.x D.x
noncomputable def graphEnd (A : ShockGraph ι) (D : ShockGraph κ) :=
  Sum.elim (A.x ∘ A.dst) (D.x ∘ D.dst)
noncomputable def graphMass (A : ShockGraph ι) (D : ShockGraph κ) := Sum.elim A.l D.l

/-- Match only nonzero shocks. Terminal graph vertices and physical
contacts do not need a partner. -/
def Matched (P : EntropyRows) (A : ShockGraph ι) (D : ShockGraph κ) : Prop :=
  ∃ e : {i // P.strength i ≠ 0} ≃ {j // graphMass A D j ≠ 0}, ∀ i,
    P.startX i.val = graphStart A D (e i).val ∧
    P.endX i.val = graphEnd A D (e i).val ∧
    P.strength i.val = graphMass A D (e i).val

theorem graph_eq {P : EntropyRows} {A : ShockGraph ι} {D : ShockGraph κ}
    (h : P.Matched A D) (γ z : ℝ) :
    P.deposited γ z = A.gain γ z + D.gain γ z := by
  obtain ⟨e,he⟩ := h
  rw [deposited_eq,weightedSteps_eq γ _ _ _ (graphStart A D) (graphEnd A D)
    (graphMass A D) e he]
  unfold weightedSteps
  rw [Fintype.sum_sum_type]
  rfl

end Glass.EntropyRows

