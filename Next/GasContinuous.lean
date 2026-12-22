import Next.SliceContinuous
import Next.BranchTotal
import Paper.Sections.StateInverse

/-! §§7.2, 8.4. Recover the physical state continuously from the matrix,
then restrict to the actual initial centres and the time-dependent state. -/

noncomputable section
open Set Metric MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ w : ℝ} {H₀ φ : ℝ → ℝ}

section
variable {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

theorem SliceRange.continuousOn {p₀ : Glass.State} {r δ C : ℝ}
    (h : SliceRange γ p₀ r δ C) (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) (hw : 0 < w) (Y : ν → ℝ) (S : Finset κ)
    {B : ℝ} (hB : B ≤ δ) :
    ContinuousOn (fun z : ((Fin L → ℝ) × ℝ × SliceState L κ ν) × ℝ =>
      sliceProfile γ H₀ φ w z.1.1 Y S z.1.2.1 z.1.2.2 z.2)
      ({q : (Fin L → ℝ) × ℝ × SliceState L κ ν |
          positiveTotal q.2.2.2.1 ≤ B ∧ q.2.2.2.2 ∈ closedBall (stateMatrix γ p₀) r} ×ˢ univ) := by
  let s := {q : (Fin L → ℝ) × ℝ × SliceState L κ ν |
      positiveTotal q.2.2.2.1 ≤ B ∧ q.2.2.2.2 ∈ closedBall (stateMatrix γ p₀) r}
  let Z := fun z : ((Fin L → ℝ) × ℝ × SliceState L κ ν) × ℝ =>
    stateMatrix γ (sliceProfile γ H₀ φ w z.1.1 Y S z.1.2.1 z.1.2.2 z.2)
  have hz : ContinuousOn Z (s ×ˢ univ) := h.matrix_continuousOn hg hc hφ hw Y S hB
  have hu : ContinuousOn (stateMatrixInverse γ ∘ Z) (s ×ˢ univ) := by
    intro z hmem
    exact (stateMatrixInverse_smooth γ (Z := Z z) (Real.exp_pos _).ne'
      (Real.exp_pos _).ne').continuousAt.comp_continuousWithinAt (hz z hmem)
  apply hu.congr
  intro z hmem
  have hr := (h.estimates hc hφ hw z.1.1 Y S z.1.2.1 z.1.2.2 B
    hmem.1.1 hB hmem.1.2).2.2.2
  exact (stateMatrixInverse_left hg (hr.physical z.2)).symm

end

local instance gasContinuousMatrixSpace : MeasurableSpace GasMatrix := borel GasMatrix
local instance gasContinuousMatrixBorel : BorelSpace GasMatrix := ⟨rfl⟩

variable {H c b M B r δ C : ℝ} {N n : ℕ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

theorem Solves.gas_continuous (h : Solves γ H₀ hw A u)
    (hr : SliceRange γ (reference γ) r δ C) (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hB : B ≤ δ)
    (hs : ∀ p t, t ∈ Icc 0 H → u p t ∈ massRegion γ M B r H N n) :
    let U := fun p t => sliceProfile γ H₀ φ (meshWidth 0 N) (u p 0).1.1 (meshCenter N)
      (principalSet H N n) t (u p t)
    ContinuousOn (fun q : Branch c b σ × ℝ × ℝ => U q.1 q.2.1 q.2.2)
      (univ ×ˢ Icc 0 H ×ˢ univ) ∧
    ∀ p, Measurable (fun q : Icc (0:ℝ) H × ℝ => trialZ γ (U p) q.1 q.2) := by
  intro U
  let s : Set (Branch c b σ × ℝ × ℝ) := univ ×ˢ Icc 0 H ×ˢ univ
  let f := fun q : Branch c b σ × ℝ × ℝ =>
    (((u q.1 0).1.1, q.2.1, u q.1 q.2.1), q.2.2)
  have h₀ : Continuous (fun p => (u p 0).1.1) := by
    simp only [h.initial, initialState]
    exact continuous_leftStart σ
  have hv : ContinuousOn (fun q : Branch c b σ × ℝ × ℝ => u q.1 q.2.1) s :=
    h.cont.comp (s := s) (f := fun q : Branch c b σ × ℝ × ℝ => (q.1,q.2.1))
      (continuous_fst.prodMk continuous_snd.fst).continuousOn
      (fun _ hq => ⟨hq.1,hq.2.1⟩)
  have hf : ContinuousOn f s :=
    ((h₀.comp continuous_fst).continuousOn.prodMk
      (continuous_snd.fst.continuousOn.prodMk hv)).prodMk continuous_snd.snd.continuousOn
  have hm : MapsTo f s
      ({q : (Fin (count H N n) → ℝ) × ℝ × EState H N n |
        positiveTotal q.2.2.2.1 ≤ B ∧ q.2.2.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r}
        ×ˢ univ) := by
    intro q hq
    exact ⟨(hs q.1 q.2.1 hq.2.1).2, mem_univ _⟩
  constructor
  · have hu := (hr.continuousOn (L := count H N n) hg hc hφ hw.1 (meshCenter N)
      (principalSet H N n) hB).comp (s := s) (f := f) hf hm
    exact hu
  · intro p
    have hz := (hr.matrix_continuousOn (L := count H N n) hg hc hφ hw.1 (meshCenter N)
      (principalSet H N n) hB).comp (s := s) (f := f) hf hm
    let g := fun q : Icc (0:ℝ) H × ℝ => (p, (q.1 : ℝ), q.2)
    have hgc : Continuous g :=
      continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    have hgm (q) : g q ∈ s := ⟨mem_univ _,q.1.property,mem_univ _⟩
    exact (hz.comp_continuous hgc hgm).measurable

end Glass.LeafTable
