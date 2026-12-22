import Next.PairOrbit
import Next.ActiveRows

/-! §7.2. Reduce the readout to active equations within the mesh. -/
noncomputable section
open Set Metric Real MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H γ c b r δ C K D : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}


theorem pair_plan (hN : 0 < N) (hH : 0 < H) (H₀ : ℝ → ℝ)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (f : CellPairField c b σ)
    (u : Branch c b σ → ℝ → EState H N n) (p : Branch c b σ) (t x : ℝ) :
    ∃ j : LaunchBatch H N, ∃ v q,
      orbitBook hH H₀ hw (pairBook hN f) u p t x =
        routedBook σ j (atLaunch H₀ hw j v) (destination hN x) q ∧
      (x ∉ meshCell 0 N (destination hN x).val → q = CellPairs.zero) := by
  let j := batchOf hH hw.1 t
  let v := u p (launchTime j)
  let P := pattern H₀ (meshWidth 0 N) (leftStart σ p) t
  exact ⟨j,v,if x ∈ meshCell 0 N (destination hN x).val then
    trimPairs f j P p (atLaunch H₀ hw j v) t (u p t) (destination hN x) x else CellPairs.zero,
    rfl,fun hn => ite_eq_right hn⟩

theorem Solves.pair_laws {f : CellPairField c b σ} {hN : 0 < N}
    (h : Solves γ H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ (pairBook hN f))) u)
    (hH : 0 < H) (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (hf : PairMeasurable f)
    (hs : ∀ p, StrictVelocities H N n (actualRate hw.1 (sampled H₀ hw
      (centreField γ H₀ φ (cellSource γ H₀ φ (pairBook hN f)))) p (u p)))
    (p : Branch c b σ) :
    let F := h.read hφ hs (orbitBook hH H₀ hw (pairBook hN f) u)
      (fun z => extendedPath hH.le (gasPath γ H₀ φ (u z))) p
    (∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, x ∈ meshCell 0 N (destination hN x).val →
      ActiveRows γ F H₀ t x) → CellLaws γ H₀ hw σ F (u p) := by
  intro F ha
  refine ⟨hf.orbit hH hc hw hN u p (h.lip p).choose_spec.continuousOn,
    (routedField_routed H₀ hw (destination hN) (trimPairs f)).route_ae hH u p,?_⟩
  exact mesh_rows_of_active hg hc hN hw hr (pair_plan hN hH H₀ hw f u p) ha

end Glass.LeafTable
