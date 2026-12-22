import Next.ArrayBounds
import Next.SnapshotTests
import Next.ChosenContinuous
import Next.ChosenChange
import Next.MatrixBounds
import Next.LoadRegular

/-! §8.4. A single modulus suffices for all active chambers and batches
once the column and payment integrals are controlled. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H c b : ℝ} {N n : ℕ} {σ : Order H N n}
    {H₀ : ℝ → ℝ} {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

variable {γ M B r δ C K D J : ℝ} {φ : ℝ → ℝ}

theorem PairsClose.mono {p q : CellPairs H N n} {a b : ℝ} (h : PairsClose p q a)
    (hab : a ≤ b) : PairsClose p q b :=
  ⟨fun l i => (h.1 l i).trans hab,fun l r => (h.2.1 l r).trans hab,
    fun r i => (h.2.2 r i).trans hab⟩

theorem MatrixBounds.arrays
    (h : MatrixBounds γ H₀ φ r δ N (count H N n) (principalSet H N n) J)
    (hr : RowRange γ r δ C K D) (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (hB : B ≤ δ) (σ : Order H N n) :
    ∃ L, ArrayBounds γ H₀ hw (actualPairs γ H₀ φ c b σ) M B r L := by
  let w := meshWidth 0 N
  let S := principalSet H N n
  let τ := (TrialLabels.table H N n).time
  let Y₀ := meshCenter N
  let h₀ := stateMatrix γ (reference γ) 0 0
  have hh : 0 < h₀ := Real.exp_pos _
  obtain ⟨A,T,hA,hT,ha⟩ := hr.load_regular (count H N n) (TrialLabels H N n)
    (Fin (10*N)) hg hc hφ hw.1
  obtain ⟨E,hE,he⟩ := chosen_bound (H := H) (N := N) (n := n) hh
  obtain ⟨F,hF,hf'⟩ := chosen_change (H := H) (N := N) (n := n) hh hA
  let L := max (E*A) (F*(J+T))
  have hJ := h.nonneg
  have hL : 0 ≤ L := (mul_nonneg hE.le hA).trans (le_max_left _ _)
  refine ⟨L,hL,?_,?_,?_⟩
  · rintro j P ⟨⟨p,t⟩,y⟩ ⟨_,u,_,hy⟩ v hv d z
    change y = atLaunch H₀ hw j u at hy
    subst y
    let Z := leftStart σ p
    let X := snapshotMatrix γ H₀ φ w Z Y₀ S t v
    have hv' := le_trans hv.2.1 hB
    have htest := hr.snapshot_tests (hw := hw) hg hc hφ hf σ j u d Z t v hv' hv.2.2
    exact (he (routedBook σ j (atLaunch H₀ hw j u) d CellPairs.zero)
      ((TrialLabels.table H N n).fullSplit hc hw hf j d (Y (readIndex H N n) u))
      (X z 0 0) (fun i => sliceQ φ w Y₀ v i z)
      (sliceVelocity γ H₀ φ w Z Y₀ S τ (launchTime j) P t v) (sliceField γ H₀ w Z S t v)
      (snapshotColumns γ H₀ φ w Z Y₀ S t v) (snapshotPayment γ H₀ φ Z S P t v z)
      htest A hA (fun i k => (ha Z Y₀ S τ (launchTime j) P t v hv' hv.2.2 z i k).1)).mono
      (le_max_left _ _)
  · rintro j P ⟨⟨p,t⟩,y⟩ ⟨hpt,u,_,hy⟩ v hv v' hv' d z
    change y = atLaunch H₀ hw j u at hy
    subst y
    let Z := leftStart σ p
    have hp := active_equivalence (p := p) (t := t) hc hw.1 hpt
    have hv₁ := le_trans hv.2.1 hB
    have hv₂ := le_trans hv'.2.1 hB
    have ht₁ := hr.snapshot_tests (hw := hw) hg hc hφ hf σ j u d Z t v hv₁ hv.2.2
    have ht₂ := hr.snapshot_tests (hw := hw) hg hc hφ hf σ j u d Z t v' hv₂ hv'.2.2
    have hb₁ : v ∈ localDomain γ r δ (count H N n) (TrialLabels H N n) (Fin (10*N)) :=
      ⟨hv₁,hv.2.2⟩
    have hb₂ : v' ∈ localDomain γ r δ (count H N n) (TrialLabels H N n) (Fin (10*N)) :=
      ⟨hv₂,hv'.2.2⟩
    have hj : J * dist v v' ≤ (J+T) * dist v v' :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hT) dist_nonneg
    have ht : T * dist v v' ≤ (J+T) * dist v v' :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hJ) dist_nonneg
    refine (hf' (routedBook σ j (atLaunch H₀ hw j u) d CellPairs.zero)
      ((TrialLabels.table H N n).fullSplit hc hw hf j d (Y (readIndex H N n) u))
      (snapshotMatrix γ H₀ φ w Z Y₀ S t v z 0 0) (snapshotMatrix γ H₀ φ w Z Y₀ S t v' z 0 0)
      (fun i => sliceQ φ w Y₀ v i z) (fun i => sliceQ φ w Y₀ v' i z)
      (sliceVelocity γ H₀ φ w Z Y₀ S τ (launchTime j) P t v)
      (sliceVelocity γ H₀ φ w Z Y₀ S τ (launchTime j) P t v')
      (sliceField γ H₀ w Z S t v) (sliceField γ H₀ w Z S t v')
      (snapshotColumns γ H₀ φ w Z Y₀ S t v) (snapshotColumns γ H₀ φ w Z Y₀ S t v')
      (snapshotPayment γ H₀ φ Z S P t v z) (snapshotPayment γ H₀ φ Z S P t v' z)
      ht₁ ht₂ (fun i k => (ha Z Y₀ S τ (launchTime j) P t v' hv₂ hv'.2.2 z i k).1)
      _ (mul_nonneg (add_nonneg hJ hT) dist_nonneg)
      (fun i => (h.columns Z t v hb₁ v' hb₂ i).trans hj)
      (fun i k => ((ha Z Y₀ S τ (launchTime j) P t v hv₁ hv.2.2 z i k).2 v' hv₂ hv'.2.2).trans ht)
      (fun l a => (h.payment Z t P hp v hb₁ v' hb₂ z l a).trans hj)).mono ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  · intro j P v hv d z
    let W := validInputs γ H₀ hw M B r c b σ j P
    let f := fun q : StepInput c b σ => (leftStart σ q.1.1,q.1.2)
    have hc' : Continuous f :=
      ((continuous_leftStart σ).comp continuous_fst.fst).prodMk continuous_fst.snd
    have h₁ := le_trans hv.2.1 hB
    have h₂ : v ∈ localDomain γ r δ (count H N n) (TrialLabels H N n) (Fin (10*N)) :=
      ⟨h₁,hv.2.2⟩
    refine chosen_continuousOn (s := W) (h := h₀) σ j d Prod.snd
      (fun q => snapshotMatrix γ H₀ φ w (f q).1 Y₀ S (f q).2 v z 0 0)
      (fun _ i => sliceQ φ w Y₀ v i z)
      (fun q => sliceVelocity γ H₀ φ w (f q).1 Y₀ S τ (launchTime j) P (f q).2 v)
      (fun q => sliceField γ H₀ w (f q).1 S (f q).2 v)
      (fun q => snapshotColumns γ H₀ φ w (f q).1 Y₀ S (f q).2 v)
      (fun q => snapshotPayment γ H₀ φ (f q).1 S P (f q).2 v z)
      (fun i => ((continuous_apply i).comp ((continuous_apply d).comp continuous_snd)).continuousOn)
      (fun i => ((h.column_cont v h₂ i).comp hc').continuousOn)
      (fun i k => ((hr.load_continuous hg hc hφ hw.1 Y₀ S τ (launchTime j) P
        v h₁ hv.2.2 z i k).comp hc').continuousOn) ?_ ?_
    · intro l a q hq
      have hp := active_equivalence (p := q.1.1) (t := q.1.2) hc hw.1 hq.1
      exact ((h.payment_cont v h₂ P hp z l a).comp hc').continuousOn q hq
    · intro q hq
      obtain ⟨y,_,hy⟩ := hq.2
      rw [hy]
      exact hr.snapshot_tests hg hc hφ hf σ j y d _ _ v h₁ hv.2.2

end Glass.LeafTable
