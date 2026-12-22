import Next.BranchFlow
import Next.StateRouting

/-! §8.1. For a solution with prelaunch velocity -1, the launch location
and time are consequences of the initial data and the sampled equation. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b : ℝ} {N n : ℕ} {H₀ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

def BeforeLaunch (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (A : MatrixField c b σ) : Prop :=
  ∀ i ∉ principalSet H N n, ∀ j p y s v, s ∈ Ico (launchTime j) (launchEnd j) →
    s < (TrialLabels.table H N n).time i →
    dCenterCLM i (sampled H₀ hw A j p y s v) = -1

theorem Solves.launched (h : Solves γ H₀ hw A u)
    (hp : BeforeLaunch H₀ hw A) (p : Branch c b σ) :
    ∀ i ∉ principalSet H N n,
      dCenterCLM i (u p ((TrialLabels.table H N n).time i)) =
        (TrialLabels.table H N n).center i := by
  intro i hi
  let T := TrialLabels.table H N n
  have ht := T.time_mem hw.1 hi
  have hH := ht.1.trans ht.2.le
  have hz : dCenterCLM i (u p 0) = T.center i + T.time i := by
    rw [h.initial]
    exact (rightStart_ordinary (b:=b) hi).1
  have he : PrefixSteps (sampled H₀ hw A) p (u p) H :=
    onStep_prefix fun j => h.step j p
  have hh := he.prelaunch hw.1 (right_mem_Icc.mpr hH) (h.ac hH p) (dCenterCLM i) hz
    (fun j s hs _ hs' => hp i hi j p _ s _ hs hs') (T.time i)
    ⟨ht.1,le_min ht.2.le le_rfl⟩
  exact hh.trans (add_sub_cancel_right _ _)

theorem Solves.launchRule (h : Solves γ H₀ hw A u) (hp : BeforeLaunch H₀ hw A)
    (p : Branch c b σ) (F : Run H N n (TrialLabels H N n))
    (hX : ∀ i, ∀ t ∈ Icc 0 H, F.d.X i t = dCenterCLM i (u p t))
    (hr : ∀ j : LaunchBatch H N, ∀ᵐ t ∂volume.restrict (Ico (launchTime j) (launchEnd j)),
      ∀ᵐ x : ℝ, (¬ Silent (F.P t x) → x ∈ meshCell 0 N (F.P t x).dest.val) ∧
        (∀ a, (F.P t x).payer a = σ.symm (comp H N n (a,j))) ∧
        (F.P t x).w = atLaunch H₀ hw j (u p (launchTime j)) (F.P t x).dest) :
    LaunchRule H₀ (originalPayers σ F) (TrialLabels.table H N n) hw :=
  LaunchRule.of_steps (readIndex H N n) hX (h.launched hp p) hr

end Glass.LeafTable
