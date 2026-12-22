import Paper.Sections.TransferRows
import Paper.Sections.TransferWitness
import Paper.Sections.PrincipalWindow
import Paper.Sections.ShiftTrace

/-! §§8.1,8.5. Routing on the integration mesh. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

def Silent (P : CrossingBook ι κ ν) : Prop :=
  (∀ l i, P.ad l i = 0 ∧ P.yad l i = 0) ∧
  (∀ l r, P.ak l r = 0 ∧ P.yak l r = 0) ∧
  (∀ r i, P.kd r i = 0 ∧ P.ykd r i = 0)

theorem Silent.rates {P : CrossingBook ι κ ν} (hz : Silent P) :
    (∀ l, P.charge l = 0) ∧ (∀ i, P.birth i = 0) ∧ (∀ r, P.source r = 0) ∧
    ∀ n, P.rate n = 0 := by
  simp [CrossingBook.charge,CrossingBook.birth,CrossingBook.source,CrossingBook.rate,
    CrossingBook.rowAD,CrossingBook.rowAK,CrossingBook.rowKD,rowAllocation,
    fun l i => (hz.1 l i).1, fun l i => (hz.1 l i).2,
    fun l r => (hz.2.1 l r).1, fun l r => (hz.2.1 l r).2,
    fun r i => (hz.2.2 r i).1, fun r i => (hz.2.2 r i).2]

def CenterHit (H : ℝ) (X : ℝ → ℝ) : Prop :=
  ∃ t ∈ Icc 0 H, X t ∈ Icc (-1:ℝ) 2 ∧ |t-H/2| ≤ 200

structure RoutedAt (a : TrialBand ι .a H) (d : TrialBand κ .d H)
    (P : CrossingBook ι κ ν) (c : ν → ℝ) (J : Finset ι) (w s x : ℝ) : Prop where
  inside : ¬ Silent P → x ∈ Icc (-1:ℝ) 2
  cell : ¬ Silent P → |x-c P.dest| ≤ w/2
  launch : ¬ Silent P → ∀ i, 0 < P.w i → ∃ t ∈ Icc 0 H, s ∈ Ico t (t+w) ∧
    d.X i t ∈ Icc (c P.dest-2*√w) (c P.dest-√w)
  payer : ¬ Silent P → ∀ r, P.payer r ∈ J ∧ ∃ t ∈ Icc 0 H, s ∈ Ico t (t+w) ∧
    hitUpdate (a.X (P.payer r)) t (c r-2*√w) = a.X (P.payer r) 0

structure MeshPlan (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (P : ℝ → ℝ → CrossingBook ι κ ν) (c : ν → ℝ) (J : Finset ι) (O : Finset κ)
    (φ : ℝ → ℝ) (w : ℝ) : Prop where
  kernel : IsLeafKernel φ
  small : w ∈ Ioc (0:ℝ) (1/16)
  left : ∀ l, AcousticBand H (-1) (a.X l) ∧ a.φ l = leafShape φ (w^5)
  right : ∀ i, AcousticBand H 1 (d.X i) ∧ d.φ i = leafShape φ (w^5)
  stationary : ∀ r, k.m r 0 = 0 ∧ k.φ r = leafShape φ (2*w) ∧ ∀ s ∈ Icc 0 H, k.X r s = c r
  ordinary : ∀ i ∈ O, d.m i 0 = 0
  target : ∀ l ∉ J, CenterHit H (a.X l)
  principal : ∀ i ∉ O, CenterHit H (d.X i)
  routing : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x, RoutedAt a d (P s x) c J w s x

def MeshAcoustic (a : TrialBand ι .a H) (d : TrialBand κ .d H) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc 0 H ∧ z.2 ∈ Icc (-1:ℝ) 2 ∧
    ((∃ l, 0 < a.labelDensity z.1 z.2 l) ∨ (∃ i, 0 < d.labelDensity z.1 z.2 i))}

end Glass
