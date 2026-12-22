import Next.BranchMass
import Next.StateSwap
import Paper.Sections.BandedVelocity
import Next.StateBands

/-! §§7–8. Build the trial from the state, the physical profile and the allocation. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b : ℝ} {N n : ℕ} {H₀ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

variable {p : Branch c b σ} {φ : ℝ → ℝ}

structure StrictVelocities (H : ℝ) (N n : ℕ) (v : ℝ → EState H N n) : Prop where
  left : ∀ i, ∀ᵐ t ∂volume.restrict (Icc 0 H), |(v t).1.1 i - 1| < 1/2
  right : ∀ i, ∀ᵐ t ∂volume.restrict (Icc 0 H), |(v t).1.2 i + 1| < 1/2

structure AcousticPaths (H : ℝ) (N n : ℕ) (v : ℝ → EState H N n) : Prop where
  left : ∀ i, AcousticBand H (-1) (fun t => (v t).1.1 i)
  right : ∀ i, AcousticBand H 1 (fun t => (v t).1.2 i)

theorem Solves.acoustic (h : Solves γ H₀ hw A u)
    (hv : StrictVelocities H N n (actualRate hw.1 (sampled H₀ hw A) p (u p))) :
    AcousticPaths H N n (u p) := by
  constructor
  · intro i
    filter_upwards [hv.left i,h.derivatives p] with t ht hd
    exact ⟨_,by simpa only [sub_eq_add_neg] using ht,aCenter_hasDerivAt i hd⟩
  · intro i
    filter_upwards [hv.right i,h.derivatives p] with t ht hd
    exact ⟨_,ht,dCenter_hasDerivAt i hd⟩

variable {v : ℝ → EState H N n}

theorem AcousticPaths.a (h : AcousticPaths H N n v) (i) :
    InSpeedBand H .a (fun t => (v t).1.1 i) := by
  filter_upwards [h.left i] with t ht
  obtain ⟨s,hs,hd⟩ := ht
  refine ⟨s,?_,hd⟩
  change s ∈ Icc (1/2:ℝ) 2
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  constructor <;> linarith

theorem AcousticPaths.d (h : AcousticPaths H N n v) (i) :
    InSpeedBand H .d (fun t => (v t).1.2 i) := by
  filter_upwards [h.right i] with t ht
  obtain ⟨s,hs,hd⟩ := ht
  refine ⟨s,?_,hd⟩
  change s ∈ Icc (-2:ℝ) (-1/2)
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  constructor <;> linarith

abbrev Allocation (H : ℝ) (N n : ℕ) :=
  ℝ → ℝ → CrossingBook (Fin (count H N n)) (TrialLabels H N n) (Fin (10*N))

open scoped NNReal
variable {M : ℝ≥0} (γ H₀)
    (hl : LipschitzOnWith M v (Icc 0 H)) (hs : AcousticPaths H N n v)
    (hφ : IsLeafKernel φ) (hw' : 0 < meshWidth 0 N)
    (P : Allocation H N n) (U : Path)

/-- The slots for hitting times, sites and costs are filled by finish. -/
def assemble : FieldRun H N n :=
  let a := aBand v hl hs.a hφ hw'
  let d := dBand v hl hs.d hφ hw'
  let k := kBand v hl (meshCenter N) hφ hw'
  ⟨a,d,k,P,U,fun t => (v t).2.2,bandSpeed a d k,
    spatialMass a d H₀ (meshWidth 0 N) (principalSet H N n),
    spatialField γ a d H₀ (meshWidth 0 N) (principalSet H N n),0,0,0⟩

theorem assembled_state : ReadsState (assemble γ H₀ hl hs hφ hw' P U) v :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,
    fun _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem assembled_speed (t : ℝ) :
    (∀ l, (assemble γ H₀ hl hs hφ hw' P U).v t (la l) ∈ Icc (1/2:ℝ) 3) ∧
    ∀ i, (assemble γ H₀ hl hs hφ hw' P U).v t (ld i) ≤ 0 := by
  have hh := bandSpeed_range (aBand v hl hs.a hφ hw') (dBand v hl hs.d hφ hw')
    (kBand v hl (meshCenter N) hφ hw') t
  exact ⟨fun l => ⟨(hh.1 l).1,(hh.1 l).2.trans (by norm_num)⟩,
    fun i => (hh.2.1 i).2.trans (by norm_num)⟩

end Glass.LeafTable
