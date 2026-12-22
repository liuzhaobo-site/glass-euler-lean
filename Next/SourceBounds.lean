import Next.CentreRegular
import Next.InitialTotal

/-! §8.4. Reduce the local ODE hypotheses to the remaining two blocks. -/
noncomputable section
open Set Metric MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H γ c b M B R δ D J : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}

structure SourceBounds (γ : ℝ) (H₀ φ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (G : SourceField c b σ) (K : ℝ≥0) (M B R : ℝ) : Prop where
  lip : ∀ j C p, ∀ y ∈ massRegion γ M B R H N n, ∀ s,
    (p,s) ∈ activeRegion H₀ (meshWidth 0 N) (launchTime j) (launchEnd j) (leftStart σ) C →
    LipschitzOnWith K (G j C p (atLaunch H₀ hw j y) s) (massRegion γ M B R H N n)
  cont : ∀ j C x, x ∈ massRegion γ M B R H N n → ContinuousOn
    (fun q : (Branch c b σ × ℝ) × LaunchWeights N (TrialLabels H N n) =>
      G j C q.1.1 q.2 q.1.2 x)
    {q | q.1 ∈ activeRegion H₀ (meshWidth 0 N) (launchTime j) (launchEnd j) (leftStart σ) C ∧
      ∃ y ∈ massRegion γ M B R H N n, q.2 = atLaunch H₀ hw j y}
  inward : InwardRegion (sampled H₀ hw (centreField γ H₀ φ G)) (initialState γ σ) (massRegion γ M B R H N n)

variable {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {G : SourceField c b σ} {K : ℝ≥0}

theorem SourceBounds.full (h : SourceBounds γ H₀ φ hw G K M B R)
    {F : ℝ} (hr : SpeedRange γ R δ D J F) (hg : 1 < γ) (hH : 512 ≤ H)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hb : b ∈ Icc (0:ℝ) 1)
    (hc' : c ≤ 1) (hM : 2*H < M) (hm : 11*b < B) (hB : B ≤ δ) :
    ∃ k, MassBounds γ H₀ hw (centreField γ H₀ φ G) k M B R := by
  obtain ⟨L,hL⟩ := hr.centre_lip H n hg hc hφ hw.1
  refine ⟨max L K,by linarith,by linarith [hb.1],hr.radius,
    initial_bounds hH hb hc' hM hm,?_,?_,h.inward⟩
  · intro j Q p y hy s hs
    exact (hL (M := M) hB G j Q p (atLaunch H₀ hw j y) s).prodMk (h.lip j Q p y hy s hs)
  · intro j Q v hv
    exact (hr.centre_continuous hg hc hφ hw.1 hB G j Q v hv).continuousOn.prodMk
      (h.cont j Q v hv)

end Glass.LeafTable

