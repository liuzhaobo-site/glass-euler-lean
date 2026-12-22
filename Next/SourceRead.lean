import Next.WaveReadout
import Next.TotalRead

/-! §8.4. Readout with the profile, mean and centre equations discharged. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b r δ C K D : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

structure SourceLaws (γ : ℝ) (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (σ : Order H N n) (F : FieldRun H N n) (v g : ℝ → EState H N n) : Prop where
  flux : ∀ᵐ t ∂volume.restrict (Icc 0 H), (g t).2.2 =
    -(∫ x in (0:ℝ)..1, stateMatrix γ (F.U t x) *
      spatialPhi γ F.a F.d F.k H₀ (meshWidth 0 N) (principalSet H N n) t x)
  data : MeasurableRows F.P
  rates : ReadsRate F g
  route : ∀ j : LaunchBatch H N, ∀ᵐ t ∂volume.restrict (Ico (launchTime j) (launchEnd j)),
    ∀ᵐ x : ℝ, (¬ Silent (F.P t x) → x ∈ meshCell 0 N (F.P t x).dest.val) ∧
      (∀ a, (F.P t x).payer a = σ.symm (comp H N n (a,j))) ∧
      (F.P t x).w = atLaunch H₀ hw j (v (launchTime j)) (F.P t x).dest
  rows : MeshRows γ F H₀ (Equiv.refl _) (sortedTag σ)
    (DyadicLabel.indices (TrialLabels.embed H N n)) (principalSet H N n)
  gaps : ∀ᵐ t ∂volume.restrict (Icc 0 H), AdjacentGaps F.a H₀ (meshWidth 0 N) t

variable {G : SourceField c b σ} {u : Branch c b σ → ℝ → EState H N n}

theorem Solves.source_read (h : Solves γ H₀ hw (centreField γ H₀ φ G) u)
    (hr : SliceRange γ (reference γ) r δ C) (hH : 0 ≤ H)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) {M B : ℝ} (hB : B ≤ δ)
    (hs : ∀ p, StrictVelocities H N n
      (actualRate hw.1 (sampled H₀ hw (centreField γ H₀ φ G)) p (u p)))
    (P : Branch c b σ → Allocation H N n) (p : Branch c b σ)
    (hm : ∀ t ∈ Icc 0 H, u p t ∈ massRegion γ M B r H N n)
    (hf : count H N n * (meshWidth 0 N)^3 ≤ 1/16) :
    let F := h.read hφ hs P (fun z => extendedPath hH (gasPath γ H₀ φ (u z))) p
    let g := actualRate hw.1 (sampled H₀ hw (centreField γ H₀ φ G)) p (u p)
    SourceLaws γ H₀ hw σ F (u p) g → SlabLaws γ H₀ hw σ F (u p) g := by
  intro F g hl
  obtain ⟨hp,ha⟩ := h.right_motion (centreField_right _ _ _ _) hH hφ hs P p
  exact ⟨⟨C*B,h.gas_profile hr hH hc hφ hB hs P p hm hl.flux⟩,
    hl.flux,hl.data,hl.rates,hp,hl.route,ha,hl.rows,h.wave_motion hH hc hφ hs P p hf hl.gaps⟩

end Glass.LeafTable

