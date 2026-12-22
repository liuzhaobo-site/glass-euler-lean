import Next.SampledRegion
import Next.StateBox
import Next.BranchFlow

/-! §8.4. Use separate bounds on positions, signed balances and mean.
The radius of the last block need not accommodate the launch centres. -/
noncomputable section
open Set Metric MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H γ c b M B R : ℝ} {N n : ℕ} {H₀ : ℝ → ℝ} {σ : Order H N n}

def region (γ M B R H : ℝ) (N n : ℕ) : Set (EState H N n) :=
  stateBox M B R (stateMatrix γ (reference γ))

structure RegionBounds (γ : ℝ) (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (A : MatrixField c b σ) (K : ℝ≥0) (M B R : ℝ) : Prop where
  centres : 0 ≤ M
  balances : 0 ≤ B
  radius : 0 < R
  initial : ∀ p : Branch c b σ, (initialState γ σ p).1 ∈ ball 0 M ∧
    (initialState γ σ p).2.1 ∈ ball 0 B
  lip : ∀ j C p, ∀ y ∈ region γ M B R H N n, ∀ s,
    (p,s) ∈ activeRegion H₀ (meshWidth 0 N) (launchTime j) (launchEnd j) (leftStart σ) C →
    LipschitzOnWith K (A j C p (atLaunch H₀ hw j y) s) (region γ M B R H N n)
  cont : ∀ j C x, x ∈ region γ M B R H N n → ContinuousOn
    (fun q : (Branch c b σ × ℝ) × LaunchWeights N (TrialLabels H N n) =>
      A j C q.1.1 q.2 q.1.2 x)
    {q | q.1 ∈ activeRegion H₀ (meshWidth 0 N) (launchTime j) (launchEnd j) (leftStart σ) C ∧
      ∃ y ∈ region γ M B R H N n, q.2 = atLaunch H₀ hw j y}
  inward : InwardRegion (sampled H₀ hw A) (initialState γ σ) (region γ M B R H N n)

variable {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {K : ℝ≥0}

theorem RegionBounds.solve (h : RegionBounds γ H₀ hw A K M B R)
    (hc : IsCutProfile H₀) (hH : 0 ≤ H) (hb : 0 < b)
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n))) :
    ∃ u, Solves γ H₀ hw A u ∧
      ∀ p t, t ∈ Icc 0 H → u p t ∈ interior (region γ M B R H N n) := by
  let _ := compact_branch hH hb c σ
  let Z := stateMatrix γ (reference γ)
  have hi (p : Branch c b σ) : initialState γ σ p ∈ interior (region γ M B R H N n) :=
    mem_interior_stateBox (h.initial p).1 (h.initial p).2 (mem_ball_self h.radius)
  obtain ⟨u,h₀,ht,hl,hi',hd,hu⟩ := sampled_region (F := A)
    (TrialLabels.table H N n) hc hH hw hr (continuous_leftStart σ)
    (continuous_Y (readIndex H N n)) (stateBox_closed M B R Z)
    (clipBox_lipschitz M B R Z) (clipBox_mem h.centres h.balances h.radius.le)
    (fun _ hx => clipBox_eq hx) h.lip h.cont (initialState_continuous γ σ) hi h.inward
  exact ⟨u,⟨h₀,ht,hl,hd,hu⟩,hi'⟩

end Glass.LeafTable
