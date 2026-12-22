import Next.SlicePairs

/-! §8.4. Only the matrix columns and the payment term require additional
integral estimates. Use the same state matrix in all rows. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H c b : ℝ} {N n : ℕ} {σ : Order H N n}
    {H₀ : ℝ → ℝ} {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

variable {γ r δ C K D w : ℝ} {φ : ℝ → ℝ}
    {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

def snapshotMatrix (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ)
    (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ) (v : SliceState L κ ν) :=
  fun z => stateMatrix γ (sliceProfile γ H₀ φ w Z Y S t v z)

def snapshotColumns (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ)
    (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ) (v : SliceState L κ ν) :=
  sliceColumns γ H₀ φ w Z Y S t v (snapshotMatrix γ H₀ φ w Z Y S t v)

def snapshotPayment (γ : ℝ) (H₀ φ : ℝ → ℝ) (Z : Fin L → ℝ)
    (S : Finset κ) (P : CutPattern L) (t : ℝ) (v : SliceState L κ (Fin (10*N))) :=
  slicePayment γ H₀ φ Z P t v (snapshotMatrix γ H₀ φ (meshWidth 0 N) Z (meshCenter N) S t v)

def localDomain (γ r δ : ℝ) (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] :
    Set (SliceState L κ ν) :=
  {v | positiveTotal v.2.1 ≤ δ ∧ v.2.2 ∈ Metric.closedBall (stateMatrix γ (reference γ)) r}

structure MatrixBounds (γ : ℝ) (H₀ φ : ℝ → ℝ) (r δ : ℝ) (N L : ℕ)
    {κ : Type} [Fintype κ] (S : Finset κ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  columns : ∀ Z t, ∀ v ∈ localDomain γ r δ L κ (Fin (10*N)),
    ∀ u ∈ localDomain γ r δ L κ (Fin (10*N)), ∀ i,
      ‖snapshotColumns γ H₀ φ (meshWidth 0 N) Z (meshCenter N) S t v i -
        snapshotColumns γ H₀ φ (meshWidth 0 N) Z (meshCenter N) S t u i‖ ≤ K * dist v u
  payment : ∀ Z t (P : CutPattern L), Equivalence P →
    ∀ v ∈ localDomain γ r δ L κ (Fin (10*N)),
    ∀ u ∈ localDomain γ r δ L κ (Fin (10*N)), ∀ x l d,
      ‖snapshotPayment γ H₀ φ Z S P t v x l d -
        snapshotPayment γ H₀ φ Z S P t u x l d‖ ≤ K * dist v u
  column_cont : ∀ v ∈ localDomain γ r δ L κ (Fin (10*N)), ∀ i,
    Continuous (fun q : (Fin L → ℝ) × ℝ =>
      snapshotColumns γ H₀ φ (meshWidth 0 N) q.1 (meshCenter N) S q.2 v i)
  payment_cont : ∀ v ∈ localDomain γ r δ L κ (Fin (10*N)),
    ∀ P : CutPattern L, Equivalence P → ∀ x l d,
    Continuous (fun q : (Fin L → ℝ) × ℝ => snapshotPayment γ H₀ φ q.1 S P q.2 v x l d)

end Glass.LeafTable
