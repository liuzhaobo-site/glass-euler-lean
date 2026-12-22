import Paper.Sections.SolvedCost
import Paper.Sections.AcousticShare

/-! (7.6). One allocation point in a fixed cell. Matrices for the
three right sides include the projected correction in the middle row.
Each launch distribution is shared by the first two rows. -/
noncomputable section
open scoped Classical
namespace Glass

abbrev Labels (ι κ ν : Type) := (ι ⊕ κ) ⊕ ν
variable {ι κ ν : Type}

def la (l : ι) : Labels ι κ ν := Sum.inl (Sum.inl l)
def ld (i : κ) : Labels ι κ ν := Sum.inl (Sum.inr i)
def lk (r : ν) : Labels ι κ ν := Sum.inr r

structure CrossingBook (ι κ ν : Type) where
  w : κ → ℝ
  dest : ν
  payer : ν → ι
  D : ι → κ → ℝ
  ad : ι → κ → ℝ
  ak : ι → ν → ℝ
  kd : ν → κ → ℝ
  yad : ι → κ → ℝ
  yak : ι → ν → ℝ
  ykd : ν → κ → ℝ

def SolvedEntry (h B σ q p D f y : ℝ) (L O I S T : GasMatrix) :=
  (f = 0 ∧ y = 0 ∧ T = 0) ∨
  ∃ A : ℝ, 0 < A ∧ RowSolved h A B σ q p D L O I S T ∧ f • rowColumn D L O I + y • S = T

namespace CrossingBook
variable [Fintype ι] [Fintype κ] [Fintype ν] (P : CrossingBook ι κ ν)

def send : Labels ι κ ν → ℝ := sendSplit ld P.w

def rowAD (l : ι) (i : κ) : Labels ι κ ν → ℝ :=
  rowAllocation (atomSplit (la l)) P.send (atomSplit (ld i)) (atomSplit (lk P.dest))
    (P.D l i) (P.ad l i) (P.yad l i)

def rowAK (l : ι) (r : ν) : Labels ι κ ν → ℝ :=
  rowAllocation (atomSplit (la l)) P.send (atomSplit (lk r)) (atomSplit (lk r))
    0 (P.ak l r) (P.yak l r)

def rowKD (r : ν) (i : κ) : Labels ι κ ν → ℝ :=
  rowAllocation (atomSplit (la (P.payer r))) (atomSplit (ld i)) (atomSplit (ld i))
    (atomSplit (lk r)) 0 (P.kd r i) (P.ykd r i)

def rate (n : Labels ι κ ν) :=
  (∑ l, ∑ i, P.rowAD l i n) + (∑ l, ∑ r, P.rowAK l r n) + (∑ r, ∑ i, P.rowKD r i n)

def gain (l : ι) := (∑ i, P.ad l i) + ∑ r, P.ak l r
def charge (l : ι) := ∑ r, ∑ i, if P.payer r = l then -P.kd r i else 0
def input (i : κ) := (∑ l, -(P.D l i * P.ad l i)) + ∑ r, P.kd r i
def birth (i : κ) := P.w i * ((∑ l, ∑ j, (1 + P.D l j) * P.ad l j) +
  ∑ l, ∑ r, P.ak l r)


structure Rules (h B : ℝ) (a : ι → ℝ) (d : κ → ℝ) (k : ν → ℝ)
    (M : Labels ι κ ν → GasMatrix) (Tad : ι → κ → GasMatrix)
    (Tak : ι → ν → GasMatrix) (Tkd : ν → κ → GasMatrix) : Prop where
  weight : FullSplit P.w
  flag : ∀ l i, P.D l i = 0 ∨ P.D l i = 1
  ad : ∀ l i, SolvedEntry h B 1 (a l) (d i) (P.D l i) (P.ad l i) (P.yad l i)
    (M (la l)) (sumColumn M P.send) (M (ld i)) (M (lk P.dest)) (Tad l i)
  ak : ∀ l r, SolvedEntry h B 1 (a l) (k r) 0 (P.ak l r) (P.yak l r)
    (M (la l)) (sumColumn M P.send) (sumColumn M P.send) (M (lk r)) (Tak l r)
  kd : ∀ r i, SolvedEntry h B (-1) (k r) (d i) 0 (P.kd r i) (P.ykd r i)
    (M (la (P.payer r))) (M (ld i)) (M (ld i)) (M (lk r)) (Tkd r i)

end CrossingBook
end Glass
