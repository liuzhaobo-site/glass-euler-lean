import Next.SlicePairs
import Next.PairLaws
import Next.PairControl

/-! §7.3. Relate the pointwise computation to the allocation variables of
the trajectory. No estimates on the coefficients enter this identification. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {hN : 0 < N}
    {u : Branch c b σ → ℝ → EState H N n}

def readPairs (γ : ℝ) (H₀ : ℝ → ℝ) (F : FieldRun H N n) (t x : ℝ)
    (σ : Order H N n) (j : LaunchBatch H N) (y : LaunchWeights N (TrialLabels H N n))
    (d : Fin (10*N)) :=
  chosenPairs (routedBook σ j y d CellPairs.zero) (stateMatrix γ (F.U t x) 0 0)
    (fun i => bandsQ F.a F.d F.k t i x) (F.v t) (F.R t)
    (meshColumns γ F H₀ (principalSet H N n) t)
    (fun l r => cellCorrection γ F.a F.U H₀ N r l t x)

def ExactPairs (γ : ℝ) (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (σ : Order H N n) (F : FieldRun H N n) (t x : ℝ) : Prop :=
  ∃ j : LaunchBatch H N, ∃ v : EState H N n, ∃ d : Fin (10*N),
    let y := atLaunch H₀ hw j v
    F.P t x = routedBook σ j y d (readPairs γ H₀ F t x σ j y d)

theorem payment_eq {L : ℕ} {κ : Type} [Fintype κ]
    (a : TrialBand (Fin L) .a H) (U : Path) (Z : Fin L → ℝ)
    (v : SliceState L κ (Fin (10*N))) (t x : ℝ) (γ : ℝ) (H₀ φ : ℝ → ℝ)
    (h₀ : (fun l => a.X l 0) = Z) (hm : ∀ l, a.m l t = max (v.2.1 (la l)) 0)
    (hq : ∀ z l, a.labelDensity t z l = sliceQ φ (meshWidth 0 N) (meshCenter N) v (la l) z) :
    (fun l r => cellCorrection γ a U H₀ N r l t x) =
      slicePayment γ H₀ φ Z (pattern H₀ (meshWidth 0 N) Z t) t v
        (fun z => stateMatrix γ (U t z)) x := by
  funext l r
  subst Z
  simp only [cellCorrection,groupCorrection,slicePayment,sliceCut,hq,hm]
  by_cases hy : x ∈ meshCell 0 N r.val
  · simp only [indicator_of_mem hy]
    congr 2
  · simp only [indicator_of_notMem hy]

set_option maxHeartbeats 700000 in
theorem Solves.exact_pairs (h : Solves γ H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ (actualBook γ H₀ φ c b σ hN))) u)
    (hH : 0 < H) (hφ : IsLeafKernel φ)
    (hs : ∀ p, StrictVelocities H N n (actualRate hw.1
      (sampled H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ (actualBook γ H₀ φ c b σ hN)))) p (u p)))
    (p : Branch c b σ) :
    let F := h.read hφ hs (orbitBook hH H₀ hw (actualBook γ H₀ φ c b σ hN) u)
      (fun z => extendedPath hH.le (gasPath γ H₀ φ (u z))) p
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ x, x ∈ meshCell 0 N (destination hN x).val →
      ExactPairs γ H₀ hw σ F t x := by
  intro F
  have ha : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ i,
      HasDerivAt (F.a.X i) (F.v t (la i)) t :=
    ae_all_iff.mpr (fun i => bandSpeed_deriv F.a F.d F.k (la i))
  have hd : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ i,
      HasDerivAt (F.d.X i) (F.v t (ld i)) t :=
    ae_all_iff.mpr (fun i => bandSpeed_deriv F.a F.d F.k (ld i))
  have hoo : ∀ᵐ t ∂volume.restrict (Icc 0 H), t ∈ Ioo (0:ℝ) H := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hoo,h.derivatives p,ha,hd] with t ht hder hal hdr
  let w := meshWidth 0 N
  let Z := leftStart σ p
  let Y₀ := meshCenter N
  let S := principalSet H N n
  let Q := pattern H₀ w Z t
  let T := TrialLabels.table H N n
  have hti : t ∈ Ico 0 H := ⟨ht.1.le,ht.2⟩
  let j := (launchTime_step hw.1 hti).choose
  let W := sliceVelocity γ H₀ φ w Z Y₀ S T.time (launchTime j) Q t (u p t)
  have he : F.U t = sliceProfile γ H₀ φ w Z Y₀ S t (u p t) := by
    have he' : F.U t = gasPath γ H₀ φ (u p) t :=
      extendedPath_eq hH.le (gasPath γ H₀ φ (u p)) ⟨ht.1.le,ht.2.le⟩
    rw [he',gasPath,h.initial]
    rfl
  have hq : sliceQ φ w Y₀ (u p t) = bandsQ F.a F.d F.k t := by
    funext i
    rcases i with (l|i)|k <;> rfl
  have hvel : F.v t = W := by
    funext i
    rcases i with (l|i)|k
    · have hy := (hal l).unique (aCenter_hasDerivAt l hder)
      rw [actualRate,dite_eq_left hti] at hy
      exact hy
    · have hy := (hdr i).unique (dCenter_hasDerivAt i hder)
      rw [actualRate,dite_eq_left hti] at hy
      exact hy
    · rfl
  have h₀ : (fun i => F.a.X i 0) = Z := by
    change (u p 0).1.1 = Z
    rw [h.initial]
    rfl
  have hf : F.R t = sliceField γ H₀ w Z S t (u p t) := by
    change spatialField (ν := Fin (10*N)) γ F.a F.d H₀ w S t = _
    unfold spatialField spatialMass
    rw [h₀]
    rfl
  let A := fun z => stateMatrix γ (sliceProfile γ H₀ φ w Z Y₀ S t (u p t) z)
  have hm : meshColumns γ F H₀ S t = sliceColumns γ H₀ φ w Z Y₀ S t (u p t) A := by
    unfold meshColumns
    rw [he,h₀]
    rfl
  intro x hx
  have hu : (fun l r => cellCorrection γ F.a F.U H₀ N r l t x) =
      slicePayment γ H₀ φ Z Q t (u p t) A x := by
    have hu' := payment_eq F.a F.U Z (u p t) t x γ H₀ φ h₀ (fun _ => rfl) (fun _ _ => rfl)
    rw [he] at hu'
    exact hu'
  have hj : batchOf hH hw.1 t = j := by
    rw [batchOf,dite_eq_left hti]
  refine ⟨j,u p (launchTime j),destination hN x,?_⟩
  let y := atLaunch H₀ hw j (u p (launchTime j))
  have hP : F.P t x = routedBook σ j y (destination hN x)
      (actualPairs γ H₀ φ c b σ j Q p y t (u p t) (destination hN x) x) := by
    change orbitBook hH H₀ hw (actualBook γ H₀ φ c b σ hN) u p t x = _
    simp only [orbitBook,actualBook,pairBook,routedField,trimPairs,hj,ite_eq_left hx,
      ite_eq_left (Ioo_subset_Icc_self ht)]
    rfl
  rw [hP]
  unfold readPairs
  rw [hvel,hf,hm,hu,← hq,he]
  rfl

end Glass.LeafTable
