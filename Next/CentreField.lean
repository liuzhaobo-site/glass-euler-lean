import Next.LeftVelocity
import Next.RightMotion

/-! §8.4. Assemble the two actual centre equations. -/
noncomputable section
open Set Metric Real MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H γ c b r δ C K D : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

abbrev SourceField (c b : ℝ) (σ : Order H N n) :=
  LaunchBatch H N → CutPattern (count H N n) → Branch c b σ →
    LaunchWeights N (TrialLabels H N n) → ℝ → EState H N n →
    (FieldLabel H N n → ℝ) × GasMatrix

def centreField (γ : ℝ) (H₀ φ : ℝ → ℝ) (G : SourceField c b σ) : MatrixField c b σ :=
  fun j P p y t v =>
  let w := meshWidth 0 N
  let Z := leftStart σ p
  let S := principalSet H N n
  ((leftVelocity γ H₀ φ w Z (meshCenter N) S P t v,
    rightVelocity γ H₀ φ w Z (meshCenter N) S (TrialLabels.table H N n).time (launchTime j) t v),
    G j P p y t v)

theorem centreField_right (γ : ℝ) (H₀ φ : ℝ → ℝ) (G : SourceField c b σ) :
    RightLaw γ H₀ φ (centreField γ H₀ φ G) := fun _ _ _ _ _ _ => rfl

variable {G : SourceField c b σ}

theorem Solves.left_rate (h : Solves γ H₀ hw (centreField γ H₀ φ G) u)
    (p : Branch c b σ) {s : ℝ} (hs : s ∈ Ico 0 H) :
    (actualRate hw.1 (sampled H₀ hw (centreField γ H₀ φ G)) p (u p) s).1.1 =
    leftVelocity γ H₀ φ (meshWidth 0 N) (u p 0).1.1 (meshCenter N) (principalSet H N n)
      (pattern H₀ (meshWidth 0 N) (u p 0).1.1 s) s (u p s) := by
  obtain ⟨j,hj⟩ := launchTime_step hw.1 hs
  have he : s < launchEnd j := by
    rw [(launchEnd_spec hw.1 j).1]
    exact lt_min hs.2 hj.2
  rw [actualRate_eq hw.1 (j := j) ⟨hj.1,he⟩,h.initial]
  rfl

theorem Solves.strict_speed (h : Solves γ H₀ hw (centreField γ H₀ φ G) u)
    (hr : SpeedRange γ r δ C K D) (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) {M B : ℝ} (hB : B ≤ δ)
    (p : Branch c b σ) (hm : ∀ t ∈ Icc 0 H, u p t ∈ massRegion γ M B r H N n) :
    StrictVelocities H N n (actualRate hw.1 (sampled H₀ hw (centreField γ H₀ φ G)) p (u p)) := by
  constructor
  · intro i
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [h.left_rate p ⟨ht.1.le,ht.2⟩]
    have hx := hm t ⟨ht.1.le,ht.2.le⟩
    exact hr.left hg hc hφ hw.1 _ _ _ _ _ _ (le_trans hx.2.1 hB) hx.2.2 i
  · intro i
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [h.right_rate (centreField_right _ _ _ _) p ⟨ht.1.le,ht.2⟩]
    have hx := hm t ⟨ht.1.le,ht.2.le⟩
    exact hr.right hg hc hφ hw.1 _ _ _ _ _ _ _ (le_trans hx.2.1 hB) hx.2.2 i

end Glass.LeafTable

