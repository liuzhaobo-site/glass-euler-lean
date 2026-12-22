import Next.SliceVelocity

/-! §§7.2,7.4. Compute the two remaining blocks from an instantaneous
crossing book. The mean block does not use the crossing book. -/
noncomputable section
open Set Metric Real MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H γ c b r δ C K D : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

abbrev CellField (c b : ℝ) (σ : Order H N n) :=
  LaunchBatch H N → CutPattern (count H N n) → Branch c b σ →
    LaunchWeights N (TrialLabels H N n) → ℝ → EState H N n → ℝ →
    CrossingBook (Fin (count H N n)) (TrialLabels H N n) (Fin (10*N))

def cellSource (γ : ℝ) (H₀ φ : ℝ → ℝ) (B : CellField c b σ) : SourceField c b σ :=
  fun j Q p y t v =>
    ((fun i => ∫ x, (B j Q p y t v x).rate i),
      sliceFlux γ H₀ φ (meshWidth 0 N) (leftStart σ p) (meshCenter N)
        (principalSet H N n) (TrialLabels.table H N n).time (launchTime j) Q t v)

def batchOf (hH : 0 < H) (hw' : 0 < meshWidth 0 N) (t : ℝ) : LaunchBatch H N :=
  if ht : t ∈ Ico 0 H then (launchTime_step hw' ht).choose
  else (launchTime_step hw' (left_mem_Ico.mpr hH)).choose

theorem batchOf_eq (hH : 0 < H) (hw' : 0 < meshWidth 0 N) {j : LaunchBatch H N}
    {t : ℝ} (ht : t ∈ Ico (launchTime j) (launchEnd j)) :
    batchOf hH hw' t = j := by
  have hs : t ∈ Ico 0 H :=
    ⟨(launchTime_mem hw' j).1.trans ht.1,ht.2.trans_le (launchEnd_spec hw' j).2.2⟩
  rw [batchOf,dite_eq_left hs]
  refine (launchTime_unique hw' hs).unique (launchTime_step hw' hs).choose_spec ⟨ht.1,?_⟩
  exact ht.2.trans_le ((launchEnd_spec hw' j).1.trans_le (min_le_right _ _))

def orbitBook (hH : 0 < H) (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (B : CellField c b σ) (u : Branch c b σ → ℝ → EState H N n)
    (p : Branch c b σ) (t : ℝ) :=
  let j := batchOf hH hw.1 t
  B j (pattern H₀ (meshWidth 0 N) (leftStart σ p) t) p
    (atLaunch H₀ hw j (u p (launchTime j))) t (u p t)

variable {B : CellField c b σ}

theorem cell_reads_rate (hH : 0 < H) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (γ : ℝ) (H₀ φ : ℝ → ℝ) (B : CellField c b σ)
    (u : Branch c b σ → ℝ → EState H N n) (p : Branch c b σ) (i : FieldLabel H N n) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H),
      balanceCLM i (actualRate hw.1 (sampled H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ B)))
        p (u p) t) = spaceRate (orbitBook hH H₀ hw B u p) i t := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hs : t ∈ Ico 0 H := ⟨ht.1.le,ht.2⟩
  have he : batchOf hH hw.1 t = (launchTime_step hw.1 hs).choose := by
    rw [batchOf,dite_eq_left hs]
  rw [actualRate,dite_eq_left hs]
  unfold spaceRate orbitBook
  simp only [he]
  rfl

end Glass.LeafTable

