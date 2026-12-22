import Next.GuardedRead
import Next.SourceRead
import Next.TotalRead

/-! §8.4. Recover the trial estimates before assuming separation. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b r δ C K D : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

structure RowLaws (γ : ℝ) (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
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

variable {G : SourceField c b σ} {u : Branch c b σ → ℝ → EState H N n}

theorem Solves.row_valid (h : Solves γ H₀ hw (centreField γ H₀ φ G) u)
    (hr : SliceRange γ (reference γ) r δ C) (hH : 0 ≤ H)
    (hg : 1 < γ) (hb : 0 ≤ b) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) {M B : ℝ} (hB : B ≤ δ)
    (hs : ∀ p, StrictVelocities H N n
      (actualRate hw.1 (sampled H₀ hw (centreField γ H₀ φ G)) p (u p)))
    (P : Branch c b σ → Allocation H N n)
    (hm : ∀ p t, t ∈ Icc 0 H → u p t ∈ massRegion γ M B r H N n) :
    let F := h.read hφ hs P (fun z => extendedPath hH (gasPath γ H₀ φ (u z)))
    (∀ p, RowLaws γ H₀ hw σ (F p) (u p)
      (actualRate hw.1 (sampled H₀ hw (centreField γ H₀ φ G)) p (u p))) →
    ∀ p, (F p).Valid γ (reference γ) c b := by
  intro F hl
  have ht (p) : ReadsState (F p) (u p) :=
    assembled_state γ H₀ (h.lip p).choose_spec (h.acoustic (hs p)) hφ hw.1
      (P p) (extendedPath hH (gasPath γ H₀ φ (u p)))
  have hmot (p) : BookMotion (F p).a (F p).d (F p).k γ (reference γ) (F p).U
      (F p).A (F p).v (F p).m (F p).R :=
    h.book hH hc (F p) (h.gas_profile hr hH hc hφ hB hs P p (hm p) (hl p).flux) (hl p).flux
  have huv := (h.gas_continuous hr hg hc hφ hB hm).1
  have hv : ContinuousOn (fun q : Branch c b σ × ℝ × ℝ => (F q.1).U q.2.1 q.2.2)
      (univ ×ˢ Icc 0 H ×ˢ Icc 0 1) := by
    apply (huv.mono (show univ ×ˢ Icc 0 H ×ˢ Icc (0:ℝ) 1 ⊆ _
      from fun q hq => ⟨hq.1,hq.2.1,mem_univ _⟩)).congr
    intro q hq
    exact congrFun (extendedPath_eq hH (gasPath γ H₀ φ (u q.1)) hq.2.1) q.2.2
  obtain ⟨hraw,_⟩ := h.raw_varies hH hb ht (fun p => (hl p).rates) hmot
    (fun p => (hl p).data) (fun p => ((hl p).rows.inside hc).equations)
    (fun p => (h.right_motion (centreField_right _ _ _ _) hH hφ hs P p).1)
    (fun p => (h.acoustic (hs p)).left) hv
  intro p
  have a := hraw p
  exact ⟨a.motion,a.rows,a.ba,a.bd,a.bk,a.eq,a.inputs,a.vel,fun _ => left_mem_Icc.mpr hH,
    fun _ => ⟨neg_nonpos.mpr one_pos.le,zero_le_two⟩,fun _ _ => le_rfl⟩

end Glass.LeafTable

