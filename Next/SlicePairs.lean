import Next.ChosenRows
import Next.PairOrbit

/-! §§7–8. The instantaneous coefficients for all three kinds of pairs.
Within the current cut pattern, differentiate the group weights in time
with the current masses fixed. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b w : ℝ} {N n L : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {κ ν : Type} [Fintype κ] [Fintype ν]

def sliceColumns (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (Y : ν → ℝ)
    (S : Finset κ) (t : ℝ) (v : SliceState L κ ν) (A : ℝ → GasMatrix) :
    Labels (Fin L) κ ν → GasMatrix :=
  Sum.elim (Sum.elim
    (principalColumn γ (-1) A (groupWeight H₀ w Z t)
      (fun l => max (v.2.1 (la l)) 0) (fun l x => leafShape φ (w^5) (x-v.1.1 l)))
    (fun i => if i ∈ S then
      principalColumn γ 1 A (fun i j => if i = j then 1 else 0)
        (fun j => max (v.2.1 (ld j)) 0) (fun j x => leafShape φ (w^5) (x-v.1.2 j)) i
      else ordinaryColumn A (fun x => leafShape φ (w^5) (x-v.1.2 i)) (gasGenerator γ (-1) 0 (-1))))
    (fun k => ordinaryColumn A (fun x => leafShape φ (2*w) (x-Y k)) (gasGenerator γ 0 (-1) 0))

def sliceCut (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (Y : ν → ℝ)
    (P : CutPattern L) (t : ℝ) (v : SliceState L κ ν) (A : ℝ → GasMatrix) (l : Fin L) :=
  let m := fun i => max (v.2.1 (la i)) 0
  cutAverage (fun i : {i // P l i} => m i.val)
    (fun i x => sliceQ φ w Y v (la i.val) x) A
    (fun i => deriv (fun s => shockField γ (-1)
      (blendMass (groupWeight H₀ w Z s) m i.val)) t)

def slicePayment (γ : ℝ) (H₀ φ : ℝ → ℝ) (Z : Fin L → ℝ) (P : CutPattern L)
    (t : ℝ) (v : SliceState L κ (Fin (10*N))) (A : ℝ → GasMatrix)
    (x : ℝ) (l : Fin L) (r : Fin (10*N)) :=
  let w := meshWidth 0 N
  (meshCell 0 N r.val).indicator (fun z =>
    sliceQ φ w (meshCenter N) v (la l) z • sliceCut γ H₀ φ w Z (meshCenter N) P t v A l) x

def actualPairs (γ : ℝ) (H₀ φ : ℝ → ℝ) (c b : ℝ) (σ : Order H N n) : CellPairField c b σ :=
  fun j P p y t v d x =>
    let Z := leftStart σ p
    let Y := meshCenter N
    let S := principalSet H N n
    let w := meshWidth 0 N
    let A := fun z => stateMatrix γ (sliceProfile γ H₀ φ w Z Y S t v z)
    chosenPairs (routedBook σ j y d CellPairs.zero) (A x 0 0) (fun i => sliceQ φ w Y v i x)
      (sliceVelocity γ H₀ φ w Z Y S (TrialLabels.table H N n).time (launchTime j) P t v)
      (sliceField γ H₀ w Z S t v) (sliceColumns γ H₀ φ w Z Y S t v A)
      (slicePayment γ H₀ φ Z P t v A x)

def actualBook (γ : ℝ) (H₀ φ : ℝ → ℝ) (c b : ℝ) (σ : Order H N n) (hN : 0 < N) :=
  pairBook hN (actualPairs γ H₀ φ c b σ)

theorem actualBook_routed (γ : ℝ) (H₀ φ : ℝ → ℝ) (c b : ℝ) (σ : Order H N n)
    (hN : 0 < N) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) :
    RoutedCell H₀ hw (actualBook γ H₀ φ c b σ hN) :=
  routedField_routed H₀ hw _ _

end Glass.LeafTable
