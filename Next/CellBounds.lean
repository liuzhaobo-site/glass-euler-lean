import Next.CellFamily
import Next.SliceFluxContinuous
import Next.SliceFluxLip

/-! §8.4. Only the allocation rates need local regularity. -/
noncomputable section
open Set Metric MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H γ c b M B R δ D J : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}

structure CellBounds (γ : ℝ) (H₀ φ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (G : CellField c b σ) (K : ℝ≥0) (M B R : ℝ) : Prop where
  lip : ∀ j C p, ∀ y ∈ massRegion γ M B R H N n, ∀ s,
    (p,s) ∈ activeRegion H₀ (meshWidth 0 N) (launchTime j) (launchEnd j) (leftStart σ) C →
    LipschitzOnWith K (fun v => (cellSource γ H₀ φ G j C p (atLaunch H₀ hw j y) s v).1)
      (massRegion γ M B R H N n)
  cont : ∀ j C x, x ∈ massRegion γ M B R H N n → ContinuousOn
    (fun q : (Branch c b σ × ℝ) × LaunchWeights N (TrialLabels H N n) =>
      (cellSource γ H₀ φ G j C q.1.1 q.2 q.1.2 x).1)
    {q | q.1 ∈ activeRegion H₀ (meshWidth 0 N) (launchTime j) (launchEnd j) (leftStart σ) C ∧
      ∃ y ∈ massRegion γ M B R H N n, q.2 = atLaunch H₀ hw j y}
  inward : InwardRegion (sampled H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ G)))
    (initialState γ σ) (massRegion γ M B R H N n)

variable {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {G : CellField c b σ} {K : ℝ≥0}

theorem CellBounds.source (h : CellBounds γ H₀ φ hw G K M B R)
    {F : ℝ} (hr : SpeedRange γ R δ D J F) (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hB : B ≤ δ) :
    ∃ k, SourceBounds γ H₀ φ hw (cellSource γ H₀ φ G) k M B R := by
  obtain ⟨A,hA,ha⟩ := hr.flux_lip (count H N n) (TrialLabels H N n) (Fin (10*N)) hg hc hφ hw.1
  let Y := meshCenter N
  let S := principalSet H N n
  let τ := (TrialLabels.table H N n).time
  refine ⟨max K ⟨A,hA⟩,?_,?_,h.inward⟩
  · intro j Q p y hy t ht
    have hz : LipschitzOnWith ⟨A,hA⟩
        (fun v => sliceFlux γ H₀ φ (meshWidth 0 N) (leftStart σ p) Y S τ (launchTime j) Q t v)
        (massRegion γ M B R H N n) := by
      refine LipschitzOnWith.of_dist_le_mul fun v hv v' hv' => ?_
      rw [dist_eq_norm]
      exact ha (leftStart σ p) Y S τ (launchTime j) Q t v v'
        (le_trans hv.2.1 hB) (le_trans hv'.2.1 hB) hv.2.2 hv'.2.2
    exact (h.lip j Q p y hy t ht).prodMk hz
  · intro j Q v hv
    let f := fun q : (Branch c b σ × ℝ) × LaunchWeights N (TrialLabels H N n) =>
      (leftStart σ q.1.1,q.1.2)
    have hf : Continuous f :=
      ((continuous_leftStart σ).comp continuous_fst.fst).prodMk continuous_fst.snd
    have hz := (hr.flux_continuous hg hc hφ hw.1 Y S τ (launchTime j) Q v
      (le_trans hv.2.1 hB) hv.2.2).comp hf
    exact (h.cont j Q v hv).prodMk hz.continuousOn

end Glass.LeafTable
